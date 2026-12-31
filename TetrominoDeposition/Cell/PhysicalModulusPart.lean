/-
Le Chen. B09 interval partition into at most two partial bottom pieces and full dyadic grid
cells with at most two full cells per level, packaged as template PieceData lists with
PartSpec certificates and count bounds.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusGrid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

/-- Certificate for a partition template t: window (t.u, t.v] lies inside a full
dyadic grid cell (t.U, t.V] at level t.j <= J, and is either a full cell or a
partial piece at level J of real length at most L_J. -/
structure PartSpec (w D : Time) (J : ℕ) (t : PieceData) : Prop where
  j_le : t.j ≤ J
  cell : ∃ m : ℕ, m < 2 ^ t.j ∧ t.U = gStart w D t.j m ∧ t.V = gEnd w D t.j m
  in_enc : t.U ≤ t.u ∧ t.v ≤ t.V
  uv_le : t.u ≤ t.v
  full_eq : t.isPart = false → t.u = t.U ∧ t.v = t.V
  part_bound : t.isPart = true →
    t.j = J ∧ ((t.v : ℝ) - (t.u : ℝ)) ≤ (dyLen D J : ℝ)

def mkFullTemplate (w D : Time) (J k idx : ℕ) : PieceData :=
  { u := gStart w D (J - k) idx, v := gEnd w D (J - k) idx,
    U := gStart w D (J - k) idx, V := gEnd w D (J - k) idx,
    xin := 0, yout := 0, d := 0, l := [],
    j := J - k, isPart := false }

def mkPartTemplate (w D : Time) (J m : ℕ) (u v : Time) : PieceData :=
  { u := u, v := v, U := gStart w D J m, V := gEnd w D J m,
    xin := 0, yout := 0, d := 0, l := [],
    j := J, isPart := true }

lemma partSpec_of_tuple_eq {w D : Time} {J : ℕ} {t p : PieceData}
    (h : PartSpec w D J t)
    (heq : (p.u, p.v, p.U, p.V, p.j, p.isPart) =
      (t.u, t.v, t.U, t.V, t.j, t.isPart)) : PartSpec w D J p := by
  simp only [Prod.mk.injEq] at heq
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := heq
  refine
    { j_le := by rw [e5]; exact h.j_le
      cell := ?_
      in_enc := ?_
      uv_le := by rw [e1, e2]; exact h.uv_le
      full_eq := ?_
      part_bound := ?_ }
  · obtain ⟨m, hm, hU, hV⟩ := h.cell
    exact ⟨m, by rw [e5]; exact hm, by rw [e3, e5]; exact hU, by rw [e4, e5]; exact hV⟩
  · exact ⟨by rw [e3, e1]; exact h.in_enc.1, by rw [e4, e2]; exact h.in_enc.2⟩
  · intro hf
    have hft : t.isPart = false := by rw [← e6]; exact hf
    obtain ⟨h1, h2⟩ := h.full_eq hft
    exact ⟨by rw [e1, e3]; exact h1, by rw [e2, e4]; exact h2⟩
  · intro hp
    have hpt : t.isPart = true := by rw [← e6]; exact hp
    obtain ⟨hj, hlen⟩ := h.part_bound hpt
    refine ⟨by rw [e5]; exact hj, ?_⟩
    rw [e1, e2]
    exact hlen

lemma partSpec_full {w D : Time} {J k idx : ℕ} (hm : idx < 2 ^ (J - k)) :
    PartSpec w D J (mkFullTemplate w D J k idx) := by
  refine
    { j_le := Nat.sub_le J k
      cell := ⟨idx, hm, rfl, rfl⟩
      in_enc := ⟨le_rfl, le_rfl⟩
      uv_le := gStart_le_gEnd w D (J - k) idx
      full_eq := fun _ => ⟨rfl, rfl⟩
      part_bound := ?_ }
  intro h
  simp [mkFullTemplate] at h

lemma partSpec_part {w D : Time} {J m : ℕ} {u v : Time} (hm : m < 2 ^ J)
    (huv : u ≤ v) (hUu : gStart w D J m ≤ u) (hvV : v ≤ gEnd w D J m)
    (hlen : (v : ℝ) - (u : ℝ) ≤ (dyLen D J : ℝ)) :
    PartSpec w D J (mkPartTemplate w D J m u v) :=
  { j_le := le_rfl
    cell := ⟨m, hm, rfl, rfl⟩
    in_enc := ⟨hUu, hvV⟩
    uv_le := huv
    full_eq := by intro h; simp [mkPartTemplate] at h
    part_bound := fun _ => ⟨rfl, hlen⟩ }

lemma timesCover_append (l₁ l₂ : List (Time × Time)) {s m t : Time}
    (h₁ : TimesCover l₁ s m) (h₂ : TimesCover l₂ m t) :
    TimesCover (l₁ ++ l₂) s t := by
  induction l₁ generalizing s with
  | nil =>
      change s = m at h₁
      subst m
      rw [List.nil_append]
      exact h₂
  | cons iv tl ih =>
      change iv.1 = s ∧ TimesCover tl iv.2 m at h₁
      rw [List.cons_append]
      change iv.1 = s ∧ TimesCover (tl ++ l₂) iv.2 t
      exact ⟨h₁.1, ih h₁.2⟩

lemma coverList_start_le {bs : List (ℕ × ℕ)} {a b : ℕ} (hcov : CoverList bs a b) :
    a ≤ b := by
  induction bs generalizing a with
  | nil =>
      change a = b at hcov
      exact le_of_eq hcov
  | cons hd tl ih =>
      obtain ⟨k, idx⟩ := hd
      change idx * 2 ^ k = a ∧ CoverList tl (a + 2 ^ k) b at hcov
      have h1 : a + 2 ^ k ≤ b := ih hcov.2
      have h2 : a ≤ a + 2 ^ k := Nat.le_add_right a _
      exact le_trans h2 h1

lemma coverList_pos_bounds {bs : List (ℕ × ℕ)} {a b : ℕ}
    (hcov : CoverList bs a b) : ∀ k idx : ℕ, (k, idx) ∈ bs →
      a ≤ idx * 2 ^ k ∧ (idx + 1) * 2 ^ k ≤ b := by
  induction bs generalizing a with
  | nil =>
      intro k idx hp
      simp at hp
  | cons hd tl ih =>
      obtain ⟨k', idx'⟩ := hd
      change idx' * 2 ^ k' = a ∧ CoverList tl (a + 2 ^ k') b at hcov
      obtain ⟨hstart, htl⟩ := hcov
      intro k idx hp
      rcases List.mem_cons.mp hp with heq | hp'
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨hkeq, hideq⟩ := heq
        subst k'
        subst idx'
        have htail_le : a + 2 ^ k ≤ b := coverList_start_le htl
        have heq_len : (idx + 1) * 2 ^ k = a + 2 ^ k := by
          rw [← hstart]
          ring
        constructor
        · exact le_of_eq hstart.symm
        · rw [heq_len]
          exact htail_le
      · obtain ⟨h1, h2⟩ := ih htl k idx hp'
        have ha : a ≤ a + 2 ^ k' := Nat.le_add_right a _
        exact ⟨le_trans ha h1, h2⟩

/-- Physical interval of a block p = (k, idx) from fine-unit dyadic cover, with
L the fine cell length at bottom level J. -/
def blkPair (w L : Time) (p : ℕ × ℕ) : Time × Time :=
  (w + ((p.2 * 2 ^ p.1 : ℕ) : Time) * L,
   w + (((p.2 + 1) * 2 ^ p.1 : ℕ) : Time) * L)

lemma timesCover_blkPair (bs : List (ℕ × ℕ)) {a b : ℕ} (hcov : CoverList bs a b)
    (w L : Time) :
    TimesCover (bs.map (blkPair w L))
      (w + (a : Time) * L) (w + (b : Time) * L) := by
  induction bs generalizing a with
  | nil =>
      change a = b at hcov
      subst b
      simp only [List.map_nil]
      change (w + (a : Time) * L) = (w + (a : Time) * L)
      rfl
  | cons hd tl ih =>
      obtain ⟨k, idx⟩ := hd
      change idx * 2 ^ k = a ∧ CoverList tl (a + 2 ^ k) b at hcov
      obtain ⟨hstart, htl⟩ := hcov
      have hnext : a + 2 ^ k = (idx + 1) * 2 ^ k := by
        rw [← hstart]
        ring
      have hblk : blkPair w L (k, idx) =
          (w + ((idx * 2 ^ k : ℕ) : Time) * L,
           w + (((idx + 1) * 2 ^ k : ℕ) : Time) * L) := rfl
      have hstart_eq : (w + ((idx * 2 ^ k : ℕ) : Time) * L) = w + (a : Time) * L := by
        rw [hstart]
      have hrec := ih htl
      simp only [List.map_cons]
      change (blkPair w L (k, idx)).1 = w + (a : Time) * L ∧
        TimesCover (tl.map (blkPair w L)) (blkPair w L (k, idx)).2
          (w + (b : Time) * L)
      rw [hblk]
      refine ⟨hstart_eq, ?_⟩
      have hend : (w + (((idx + 1) * 2 ^ k : ℕ) : Time) * L) =
          w + ((a + 2 ^ k : ℕ) : Time) * L := by
        rw [← hnext]
      rw [hend]
      exact hrec

lemma blkPair_eq_grid (w D : Time) {J k : ℕ} (hk : k ≤ J) (idx : ℕ) :
    blkPair w (dyLen D J) (k, idx) =
      (gStart w D (J - k) idx, gEnd w D (J - k) idx) := by
  have hL : dyLen D (J - k) = ((2 : Time) ^ k) * dyLen D J := dyLen_sub D hk
  unfold blkPair gStart gEnd
  rw [hL]
  refine Prod.ext ?_ ?_
  · dsimp only
    simp only [Nat.cast_mul, Nat.cast_pow]
    ring
  · dsimp only
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    ring

lemma gStart_coe (w D : Time) (j m : ℕ) :
    (gStart w D j m : ℝ) = (w : ℝ) + (m : ℝ) * (dyLen D j : ℝ) := by
  simp only [gStart, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]

lemma gEnd_coe (w D : Time) (j m : ℕ) :
    (gEnd w D j m : ℝ) = (w : ℝ) + ((m + 1 : ℕ) : ℝ) * (dyLen D j : ℝ) := by
  simp only [gEnd, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast]

lemma gEnd_eq_next_start (w D : Time) (j m : ℕ) :
    gEnd w D j m = gStart w D j (m + 1) := rfl

lemma partSpec_part_real {w D : Time} {J m : ℕ} {u v : Time} (hm : m < 2 ^ J)
    (huv : u ≤ v)
    (hUu : (gStart w D J m : ℝ) ≤ (u : ℝ))
    (hvV : (v : ℝ) ≤ (gEnd w D J m : ℝ))
    (hlen : (v : ℝ) - (u : ℝ) ≤ (dyLen D J : ℝ)) :
    PartSpec w D J (mkPartTemplate w D J m u v) := by
  apply partSpec_part hm huv
  · exact_mod_cast hUu
  · exact_mod_cast hvV
  · exact hlen

lemma map_mkFull_uv (bs : List (ℕ × ℕ)) (w D : Time) (J : ℕ)
    (hbsJ : ∀ p ∈ bs, p.1 ≤ J) :
    (bs.map (fun p => mkFullTemplate w D J p.1 p.2)).map (fun t => (t.u, t.v)) =
      bs.map (blkPair w (dyLen D J)) := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨k, idx⟩ := hd
      have hk : k ≤ J := hbsJ (k, idx) (by simp)
      have hhead : (gStart w D (J - k) idx, gEnd w D (J - k) idx) =
          blkPair w (dyLen D J) (k, idx) := (blkPair_eq_grid w D hk idx).symm
      have htlJ : ∀ p ∈ tl, p.1 ≤ J := fun p hp => hbsJ p (by simp [hp])
      simp only [List.map_cons]
      rw [ih htlJ]
      exact congrArg (fun x => x :: _) hhead

/-- Pure real bounds for the left partial piece (A, W + α L] with enclosing
fine cell index mL = α - 1. -/
lemma part_left_real {W A L : ℝ} {α : ℕ} (hL : 0 < L)
    (hxa0 : 0 ≤ (A - W) / L) (hα_ge : (A - W) / L ≤ (α : ℝ))
    (hα_lt : (α : ℝ) < (A - W) / L + 1) :
    (W + ((α - 1 : ℕ) : ℝ) * L ≤ A) ∧
      (W + (α : ℝ) * L ≤ W + ((α - 1 + 1 : ℕ) : ℝ) * L) ∧
      ((W + (α : ℝ) * L) - A ≤ L) := by
  have hxa_mul : ((A - W) / L) * L = A - W := div_mul_cancel₀ _ (ne_of_gt hL)
  have hge_mul := mul_le_mul_of_nonneg_right hα_ge hL.le
  rw [hxa_mul] at hge_mul
  have hlt_mul := mul_lt_mul_of_pos_right hα_lt hL
  rw [add_mul, one_mul, hxa_mul] at hlt_mul
  rcases Nat.eq_zero_or_pos α with hα0 | hαpos
  · have hx0 : (A - W) / L = 0 := by
      rw [hα0, Nat.cast_zero] at hα_ge
      exact le_antisymm hα_ge hxa0
    have hAW : A - W = 0 := by
      rw [← hxa_mul, hx0, zero_mul]
    refine ⟨?_, ?_, ?_⟩
    · have e1 : (α - 1 : ℕ) = 0 := by rw [hα0]
      rw [e1]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith
    · have e2 : (α - 1 + 1 : ℕ) = 1 := by rw [hα0]
      rw [e2]
      simp only [Nat.cast_one, one_mul]
      have h0 : (α : ℝ) * L = 0 := by rw [hα0, Nat.cast_zero, zero_mul]
      linarith
    · rw [hα0, Nat.cast_zero, zero_mul, add_zero]
      linarith
  · have hα1 : 1 ≤ α := hαpos
    have hcast : ((α - 1 : ℕ) : ℝ) = (α : ℝ) - 1 := by
      rw [Nat.cast_sub hα1, Nat.cast_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcast]
      linarith
    · have heq : W + (α : ℝ) * L = W + ((α - 1 + 1 : ℕ) : ℝ) * L := by
        rw [show α - 1 + 1 = α from by omega]
      exact le_of_eq heq
    · linarith

/-- Pure real bounds for the right partial piece (W + β L, B] with enclosing
fine cell index mR = min β (2^J - 1). -/
lemma part_right_real {W B L : ℝ} {J β : ℕ} (hL : 0 < L) (hβ2J : β ≤ 2 ^ J)
    (hxb_le2J : (B - W) / L ≤ ((2 ^ J : ℕ) : ℝ))
    (hxb_lt : (B - W) / L < (β : ℝ) + 1) :
    (W + ((min β (2 ^ J - 1) : ℕ) : ℝ) * L ≤ W + (β : ℝ) * L) ∧
      (B ≤ W + ((min β (2 ^ J - 1) + 1 : ℕ) : ℝ) * L) := by
  have hxb_mul : ((B - W) / L) * L = B - W := div_mul_cancel₀ _ (ne_of_gt hL)
  constructor
  · have hmle : min β (2 ^ J - 1) ≤ β := min_le_left _ _
    have hmle_r : ((min β (2 ^ J - 1) : ℕ) : ℝ) ≤ (β : ℝ) := by exact_mod_cast hmle
    have hmul := mul_le_mul_of_nonneg_right hmle_r hL.le
    linarith
  · have hxb_le : (B - W) / L ≤ (β : ℝ) + 1 := le_of_lt hxb_lt
    have hmul := mul_le_mul_of_nonneg_right hxb_le hL.le
    rw [hxb_mul] at hmul
    by_cases hmR : min β (2 ^ J - 1) = β
    · have hm1 : min β (2 ^ J - 1) + 1 = β + 1 := by rw [hmR]
      rw [hm1]
      have hc : ((β + 1 : ℕ) : ℝ) = (β : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hc]
      linarith
    · have hmEq : min β (2 ^ J - 1) = 2 ^ J - 1 := min_eq_right (by omega)
      have hm1 : min β (2 ^ J - 1) + 1 = 2 ^ J := by
        rw [hmEq]
        have h2J : 0 < 2 ^ J := pow_pos (by norm_num : (0 : ℕ) < 2) J
        omega
      rw [hm1]
      have hmul2 := mul_le_mul_of_nonneg_right hxb_le2J hL.le
      rw [hxb_mul] at hmul2
      linarith

lemma part_aux_le {w D : Time} {a b : Time} {J α β : ℕ}
    (hαβ : α ≤ β) (hβ2J : β ≤ 2 ^ J)
    (hLr_pos : 0 < (dyLen D J : ℝ))
    (hxa0 : 0 ≤ ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ))
    (hxb_le2J : ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) ≤ ((2 ^ J : ℕ) : ℝ))
    (hα_ge : ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) ≤ (α : ℝ))
    (hα_lt : (α : ℝ) < ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) + 1)
    (hβ_le_xb : (β : ℝ) ≤ ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ))
    (hxb_lt : ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) < (β : ℝ) + 1)
    (_hab : a ≤ b) :
    ∃ (tL tR : PieceData) (mid : List PieceData),
      (∀ t ∈ tL :: (mid ++ [tR]), PartSpec w D J t) ∧
      tL.isPart = true ∧ tR.isPart = true ∧
      (∀ t ∈ mid, t.isPart = false) ∧
      (∀ j : ℕ, (mid.countP (fun t => decide (t.j = j))) ≤ 2) ∧
      TimesCover ((tL :: (mid ++ [tR])).map (fun p => (p.u, p.v))) a b := by
  have hxa_mul : (((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ)) * (dyLen D J : ℝ) =
      (a : ℝ) - (w : ℝ) := div_mul_cancel₀ _ (ne_of_gt hLr_pos)
  have hxb_mul : (((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ)) * (dyLen D J : ℝ) =
      (b : ℝ) - (w : ℝ) := div_mul_cancel₀ _ (ne_of_gt hLr_pos)
  obtain ⟨u_mid, hu_mid_def⟩ : ∃ x : Time, x = gStart w D J α := ⟨_, rfl⟩
  obtain ⟨v_mid, hv_mid_def⟩ : ∃ x : Time, x = gStart w D J β := ⟨_, rfl⟩
  have hu_mid_r : (u_mid : ℝ) = (w : ℝ) + (α : ℝ) * (dyLen D J : ℝ) := by
    rw [hu_mid_def]
    exact gStart_coe w D J α
  have hv_mid_r : (v_mid : ℝ) = (w : ℝ) + (β : ℝ) * (dyLen D J : ℝ) := by
    rw [hv_mid_def]
    exact gStart_coe w D J β
  obtain ⟨hL1, hL2, hL3⟩ := part_left_real (W := (w : ℝ)) (A := (a : ℝ))
    (L := (dyLen D J : ℝ)) hLr_pos hxa0 hα_ge hα_lt
  have hge_mul := mul_le_mul_of_nonneg_right hα_ge hLr_pos.le
  rw [hxa_mul] at hge_mul
  have ha_u_r : (a : ℝ) ≤ (u_mid : ℝ) := by rw [hu_mid_r]; linarith
  have ha_u : a ≤ u_mid := by exact_mod_cast ha_u_r
  have hu_uv : u_mid ≤ v_mid := by
    have hαβr : (α : ℝ) ≤ (β : ℝ) := by exact_mod_cast hαβ
    have hmul := mul_le_mul_of_nonneg_right hαβr hLr_pos.le
    have hr : (u_mid : ℝ) ≤ (v_mid : ℝ) := by rw [hu_mid_r, hv_mid_r]; linarith
    exact_mod_cast hr
  have hv_b : v_mid ≤ b := by
    have hmul := mul_le_mul_of_nonneg_right hβ_le_xb hLr_pos.le
    rw [hxb_mul] at hmul
    have hr : (v_mid : ℝ) ≤ (b : ℝ) := by rw [hv_mid_r]; linarith
    exact_mod_cast hr
  have hUu_L_real : (gStart w D J (α - 1) : ℝ) ≤ (a : ℝ) := by
    rw [gStart_coe]
    exact hL1
  have hvV_L_real : (u_mid : ℝ) ≤ (gEnd w D J (α - 1) : ℝ) := by
    rw [hu_mid_r, gEnd_coe]
    exact hL2
  have hlenL_real : (u_mid : ℝ) - (a : ℝ) ≤ (dyLen D J : ℝ) := by
    rw [hu_mid_r]
    exact hL3
  obtain ⟨hmR1, hmR2⟩ := part_right_real (W := (w : ℝ)) (B := (b : ℝ))
    (L := (dyLen D J : ℝ)) (J := J) (β := β) hLr_pos hβ2J hxb_le2J hxb_lt
  have hUu_R_real : (gStart w D J (min β (2 ^ J - 1)) : ℝ) ≤ (v_mid : ℝ) := by
    rw [gStart_coe, hv_mid_r]
    exact hmR1
  have hvV_R_real : (b : ℝ) ≤ (gEnd w D J (min β (2 ^ J - 1)) : ℝ) := by
    rw [gEnd_coe]
    exact hmR2
  have hlenR_real : (b : ℝ) - (v_mid : ℝ) ≤ (dyLen D J : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hxb_lt hLr_pos
    rw [hxb_mul] at hmul
    simp only [add_mul, one_mul] at hmul
    rw [hv_mid_r]
    linarith
  have hmL_lt : α - 1 < 2 ^ J := by
    have hα2J : α ≤ 2 ^ J := le_trans hαβ hβ2J
    have h2J1 : 1 ≤ 2 ^ J := Nat.one_le_pow J 2 (by norm_num)
    omega
  have hmR_lt : min β (2 ^ J - 1) < 2 ^ J := by
    have h2J1 : 1 ≤ 2 ^ J := Nat.one_le_pow J 2 (by norm_num)
    have hle : min β (2 ^ J - 1) ≤ 2 ^ J - 1 := min_le_right _ _
    omega
  obtain ⟨tL, htL_def⟩ : ∃ t : PieceData, t = mkPartTemplate w D J (α - 1) a u_mid := ⟨_, rfl⟩
  obtain ⟨tR, htR_def⟩ : ∃ t : PieceData,
      t = mkPartTemplate w D J (min β (2 ^ J - 1)) v_mid b := ⟨_, rfl⟩
  have htLspec : PartSpec w D J tL := by
    rw [htL_def]
    exact partSpec_part_real hmL_lt ha_u hUu_L_real hvV_L_real hlenL_real
  have htRspec : PartSpec w D J tR := by
    rw [htR_def]
    apply partSpec_part_real hmR_lt hv_b hUu_R_real hvV_R_real hlenR_real
  obtain ⟨bs, hcovB, hlevelB⟩ := exists_dyadic_cover α β hαβ
  obtain ⟨mid, hmid_def⟩ : ∃ m : List PieceData,
      m = bs.map (fun p => mkFullTemplate w D J p.1 p.2) := ⟨_, rfl⟩
  have hkJ_of_mem : ∀ p ∈ bs, p.1 ≤ J := by
    rintro ⟨k, idx⟩ hp
    have hpos := coverList_pos_bounds hcovB k idx hp
    have hpowk : 2 ^ k ≤ (idx + 1) * 2 ^ k := by simp
    have hpowJ : 2 ^ k ≤ 2 ^ J := le_trans hpowk (le_trans hpos.2 hβ2J)
    exact (Nat.pow_le_pow_iff_right (by norm_num : (1 : ℕ) < 2)).mp hpowJ
  have hmid_spec : ∀ t ∈ mid, PartSpec w D J t ∧ t.isPart = false := by
    intro t ht
    rw [hmid_def] at ht
    obtain ⟨⟨k, idx⟩, hp, rfl⟩ := List.mem_map.mp ht
    have hk := hkJ_of_mem (k, idx) hp
    have hpos := coverList_pos_bounds hcovB k idx hp
    have h2J_eq : 2 ^ J = 2 ^ (J - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hmul_le : (idx + 1) * 2 ^ k ≤ 2 ^ (J - k) * 2 ^ k := by
      rw [← h2J_eq]
      exact le_trans hpos.2 hβ2J
    have hidx_le : idx + 1 ≤ 2 ^ (J - k) :=
      Nat.le_of_mul_le_mul_right hmul_le (pow_pos (by norm_num : (0 : ℕ) < 2) k)
    have hm_idx : idx < 2 ^ (J - k) := by omega
    exact ⟨partSpec_full hm_idx, rfl⟩
  have hmid_count : ∀ j : ℕ, (mid.countP (fun t => decide (t.j = j))) ≤ 2 := by
    intro j
    by_cases hjJ : j ≤ J
    · rw [hmid_def]
      simp only [List.countP_map, Function.comp_def, mkFullTemplate]
      have hcongr : bs.countP (fun p : ℕ × ℕ => decide (J - p.1 = j)) =
          bs.countP (fun p : ℕ × ℕ => decide (p.1 = J - j)) := by
        apply List.countP_congr
        intro x hx
        simp only [decide_eq_true_eq]
        have hxJ : x.1 ≤ J := hkJ_of_mem x hx
        omega
      rw [hcongr]
      exact hlevelB (J - j)
    · have h0 : mid.countP (fun t => decide (t.j = j)) = 0 := by
        refine List.countP_eq_zero.mpr (fun t ht => ?_)
        simp only [decide_eq_true_eq]
        intro heq
        have htj : t.j ≤ J := (hmid_spec t ht).1.j_le
        omega
      rw [h0]
      exact Nat.zero_le 2
  have htLpart : tL.isPart = true := by simp only [htL_def, mkPartTemplate]
  have htRpart : tR.isPart = true := by simp only [htR_def, mkPartTemplate]
  refine ⟨tL, tR, mid, ?_, htLpart, htRpart, fun t ht => (hmid_spec t ht).2, hmid_count, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact htLspec
    · rcases List.mem_append.mp ht' with hm | htRmem
      · exact (hmid_spec t hm).1
      · have hteq : t = tR := by simpa using htRmem
        subst t
        exact htRspec
  · have hLt_u : tL.u = a := by simp only [htL_def, mkPartTemplate]
    have hLt_v : tL.v = u_mid := by simp only [htL_def, mkPartTemplate]
    have hRt_pair : ((tR.u, tR.v) : Time × Time) = (v_mid, b) :=
      Prod.ext (by simp only [htR_def, mkPartTemplate]) (by simp only [htR_def, mkPartTemplate])
    have hMid_uv : mid.map (fun t => (t.u, t.v)) = bs.map (blkPair w (dyLen D J)) := by
      rw [hmid_def]
      exact map_mkFull_uv bs w D J hkJ_of_mem
    have hMid : TimesCover (mid.map (fun t => (t.u, t.v))) u_mid v_mid := by
      rw [hMid_uv]
      have htc := timesCover_blkPair bs hcovB w (dyLen D J)
      have hus : u_mid = w + (α : Time) * dyLen D J := by
        rw [hu_mid_def]
        rfl
      have hvs : v_mid = w + (β : Time) * dyLen D J := by
        rw [hv_mid_def]
        rfl
      rw [hus, hvs]
      exact htc
    simp only [List.map_cons, List.map_append, List.map_nil]
    change tL.u = a ∧ TimesCover ((mid.map (fun t => (t.u, t.v))) ++ [(tR.u, tR.v)]) tL.v b
    rw [hLt_v, hRt_pair]
    refine ⟨hLt_u, timesCover_append _ _ hMid ?_⟩
    exact ⟨rfl, rfl⟩

lemma part_aux_gt {w D : Time} {a b : Time} {J α β : ℕ}
    (hβα : β < α) (hα2J : α ≤ 2 ^ J) (hLr_pos : 0 < (dyLen D J : ℝ))
    (hxa0 : 0 ≤ ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ))
    (hα_ge : ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) ≤ (α : ℝ))
    (hα_lt : (α : ℝ) < ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) + 1)
    (hxb_lt : ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) < (β : ℝ) + 1)
    (hab : a ≤ b) :
    ∃ (tL tR : PieceData) (mid : List PieceData),
      (∀ t ∈ tL :: (mid ++ [tR]), PartSpec w D J t) ∧
      tL.isPart = true ∧ tR.isPart = true ∧
      (∀ t ∈ mid, t.isPart = false) ∧
      (∀ j : ℕ, (mid.countP (fun t => decide (t.j = j))) ≤ 2) ∧
      TimesCover ((tL :: (mid ++ [tR])).map (fun p => (p.u, p.v))) a b := by
  have hxa_mul : (((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ)) * (dyLen D J : ℝ) =
      (a : ℝ) - (w : ℝ) := div_mul_cancel₀ _ (ne_of_gt hLr_pos)
  have hxb_mul : (((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ)) * (dyLen D J : ℝ) =
      (b : ℝ) - (w : ℝ) := div_mul_cancel₀ _ (ne_of_gt hLr_pos)
  have hxa_lt : (α : ℝ) ≤ ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) + 1 :=
    le_of_lt hα_lt
  have hge_mul := mul_le_mul_of_nonneg_right hα_ge hLr_pos.le
  rw [hxa_mul] at hge_mul
  have hβ1α_r : (β : ℝ) + 1 ≤ (α : ℝ) := by
    have hnat : β + 1 ≤ α := by omega
    exact_mod_cast hnat
  have hxb_lt_alpha : ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) < (α : ℝ) := by
    linarith
  obtain ⟨hL1, hL2, _hL3⟩ := part_left_real (W := (w : ℝ)) (A := (a : ℝ))
    (L := (dyLen D J : ℝ)) hLr_pos hxa0 hα_ge hα_lt
  have hmL_lt : α - 1 < 2 ^ J := by
    have h2J1 : 1 ≤ 2 ^ J := Nat.one_le_pow J 2 (by norm_num)
    omega
  have hU_le_a_real : (gStart w D J (α - 1) : ℝ) ≤ (a : ℝ) := by
    rw [gStart_coe]
    exact hL1
  have ha_le_V_real : (a : ℝ) ≤ (gEnd w D J (α - 1) : ℝ) := by
    rw [gEnd_coe]
    have hge1 : (a : ℝ) ≤ (w : ℝ) + (α : ℝ) * (dyLen D J : ℝ) := by
      linarith
    linarith
  have hb_lt_V_real : (b : ℝ) < (gEnd w D J (α - 1) : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hxb_lt_alpha hLr_pos
    rw [hxb_mul] at hmul
    have hgE : (gEnd w D J (α - 1) : ℝ) =
        (w : ℝ) + ((α - 1 + 1 : ℕ) : ℝ) * (dyLen D J : ℝ) := gEnd_coe w D J (α - 1)
    rw [hgE, show α - 1 + 1 = α from by omega]
    linarith
  have hlenR_real : (b : ℝ) - (a : ℝ) ≤ (dyLen D J : ℝ) := by
    have hdiff : ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) -
        ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) < 1 := by
      linarith
    have hmul := mul_lt_mul_of_pos_right hdiff hLr_pos
    rw [sub_mul, hxb_mul, hxa_mul] at hmul
    simp only [one_mul] at hmul
    linarith
  have hlenL_real : (a : ℝ) - (a : ℝ) ≤ (dyLen D J : ℝ) := by simp
  obtain ⟨tL, htL_def⟩ : ∃ t : PieceData,
      t = mkPartTemplate w D J (α - 1) a a := ⟨_, rfl⟩
  obtain ⟨tR, htR_def⟩ : ∃ t : PieceData,
      t = mkPartTemplate w D J (α - 1) a b := ⟨_, rfl⟩
  have htLspec : PartSpec w D J tL := by
    rw [htL_def]
    exact partSpec_part_real hmL_lt le_rfl hU_le_a_real ha_le_V_real hlenL_real
  have htRspec : PartSpec w D J tR := by
    rw [htR_def]
    exact partSpec_part_real hmL_lt hab hU_le_a_real (le_of_lt hb_lt_V_real) hlenR_real
  have htLpart : tL.isPart = true := by simp only [htL_def, mkPartTemplate]
  have htRpart : tR.isPart = true := by simp only [htR_def, mkPartTemplate]
  refine ⟨tL, tR, [], ?_, htLpart, htRpart, by simp, by intro j; simp, ?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact htLspec
    · rw [List.nil_append] at ht'
      have hteq : t = tR := by simpa using ht'
      subst t
      exact htRspec
  · have hLt_u : tL.u = a := by simp only [htL_def, mkPartTemplate]
    have hLt_v : tL.v = a := by simp only [htL_def, mkPartTemplate]
    have hRt_u : tR.u = a := by simp only [htR_def, mkPartTemplate]
    have hRt_v : tR.v = b := by simp only [htR_def, mkPartTemplate]
    simp only [List.map_cons, List.map_nil, List.nil_append]
    change tL.u = a ∧ TimesCover [(tR.u, tR.v)] tL.v b
    have htc2 : TimesCover [(tR.u, tR.v)] tL.v b := by
      rw [hLt_v, hRt_u, hRt_v]
      exact ⟨rfl, rfl⟩
    exact ⟨hLt_u, htc2⟩

/-- Existence of the dyadic partition template list [tL] ++ mid ++ [tR] for any
sub-interval (a, b] of (w, w+D], with at most 2 middle cells per level. -/
lemma exists_part_templates {w D a b : Time} {J : ℕ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hLJ : t₀ ≤ (dyLen D J : ℝ))
    (hwa : w ≤ a) (hab : a ≤ b) (hbwD : b ≤ w + D) :
    ∃ (tL tR : PieceData) (mid : List PieceData),
      (∀ t ∈ tL :: (mid ++ [tR]), PartSpec w D J t) ∧
      tL.isPart = true ∧ tR.isPart = true ∧
      (∀ t ∈ mid, t.isPart = false) ∧
      (∀ j : ℕ, (mid.countP (fun t => decide (t.j = j))) ≤ 2) ∧
      TimesCover ((tL :: (mid ++ [tR])).map (fun p => (p.u, p.v))) a b := by
  have hLr_pos : 0 < (dyLen D J : ℝ) := lt_of_lt_of_le ht₀ hLJ
  have hw_a_r : (w : ℝ) ≤ (a : ℝ) := by exact_mod_cast hwa
  have ha_b_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hxa0 : 0 ≤ ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) :=
    div_nonneg (by linarith) hLr_pos.le
  have hxb_nonneg : 0 ≤ ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) :=
    div_nonneg (by linarith) hLr_pos.le
  have hLr_eq : (dyLen D J : ℝ) = (D : ℝ) / (2 : ℝ) ^ J := dyLen_coe D J
  have h2J_cast : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by norm_cast
  have h2JL : ((2 ^ J : ℕ) : ℝ) * (dyLen D J : ℝ) = (D : ℝ) := by
    rw [h2J_cast, hLr_eq]
    exact mul_div_cancel₀ (D : ℝ) (pow_ne_zero J (by norm_num : (2 : ℝ) ≠ 0))
  have hbw_r : (b : ℝ) ≤ (w : ℝ) + (D : ℝ) := by
    have h1 : (b : ℝ) ≤ ((w + D : Time) : ℝ) := by exact_mod_cast hbwD
    rw [NNReal.coe_add] at h1
    exact h1
  have hxb_le2J : ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by
    apply (div_le_iff₀ hLr_pos).mpr
    rw [h2JL]
    linarith
  have hxa_le_xb : ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) ≤
      ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) := by
    apply (div_le_div_iff₀ hLr_pos hLr_pos).mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hLr_pos.le
  have hxa_le2J : ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) :=
    le_trans hxa_le_xb hxb_le2J
  obtain ⟨α, hαdef⟩ : ∃ n : ℕ, n = ⌈((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨β₀, hβ₀def⟩ : ∃ n : ℕ, n = ⌊((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ n : ℕ, n = min β₀ (2 ^ J) := ⟨_, rfl⟩
  have hα_ge : ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) ≤ (α : ℝ) := by
    rw [hαdef]
    exact Nat.le_ceil _
  have hα_lt : (α : ℝ) < ((a : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) + 1 := by
    rw [hαdef]
    exact Nat.ceil_lt_add_one hxa0
  have hα2J : α ≤ 2 ^ J := by
    rw [hαdef]
    exact (Nat.ceil_le).mpr hxa_le2J
  have hβ_le_β₀ : β ≤ β₀ := by rw [hβdef]; exact min_le_left _ _
  have hβ2J : β ≤ 2 ^ J := by rw [hβdef]; exact min_le_right _ _
  have hβ_le_xb : (β : ℝ) ≤ ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) := by
    have h1 : (β : ℝ) ≤ (β₀ : ℝ) := by exact_mod_cast hβ_le_β₀
    have h2 : (β₀ : ℝ) ≤ ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) := by
      rw [hβ₀def]
      exact Nat.floor_le hxb_nonneg
    linarith
  have hxb_lt : ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) < (β : ℝ) + 1 := by
    by_cases hβc : β₀ ≤ 2 ^ J
    · have hβeq : β = β₀ := by rw [hβdef]; exact min_eq_left hβc
      have h1 : ((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ) < (β₀ : ℝ) + 1 := by
        have hlt := Nat.lt_floor_add_one (((b : ℝ) - (w : ℝ)) / (dyLen D J : ℝ))
        rw [← hβ₀def] at hlt
        exact hlt
      have h2 : (β : ℝ) = (β₀ : ℝ) := by rw [hβeq]
      linarith
    · have hβ_eq2J : β = 2 ^ J := by
        rw [hβdef]
        exact min_eq_right (by omega)
      have h1 : (β : ℝ) = ((2 ^ J : ℕ) : ℝ) := by rw [hβ_eq2J]
      linarith
  by_cases hαβ : α ≤ β
  · exact part_aux_le hαβ hβ2J hLr_pos hxa0 hxb_le2J hα_ge hα_lt hβ_le_xb hxb_lt hab
  · exact part_aux_gt (by omega) hα2J hLr_pos hxa0 hα_ge hα_lt hxb_lt hab

end PhysicalModulus

end TetrominoDeposition.Cell
