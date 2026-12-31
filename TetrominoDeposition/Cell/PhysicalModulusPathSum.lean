/-
Le Chen. B09 list sum and PieceChain concatenation helpers, per-level count bounds, and
level-wise error sum bound for a list of pieces. Pure deterministic algebra.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusPieceBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

lemma list_map_sum_add (L : List PieceData) (f e : PieceData → ℝ) :
    (L.map (fun p => f p + e p)).sum = (L.map f).sum + (L.map e).sum := by
  induction L with
  | nil => simp
  | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

lemma list_map_scale_const (L : List PieceData) (f : PieceData → ℝ) (c : ℝ) :
    (L.map (fun p => c * f p)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

lemma list_sum_map_div (L : List PieceData) (f : PieceData → ℝ) (c : ℝ) :
    (L.map (fun p => f p / c)).sum = (L.map f).sum / c := by
  induction L with
  | nil => simp
  | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

lemma list_map_sum_nonneg (L : List PieceData) (f : PieceData → ℝ)
    (hf : ∀ p ∈ L, 0 ≤ f p) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons p tl ih =>
      have hp : 0 ≤ f p := hf p (by simp)
      have htl : 0 ≤ (tl.map f).sum := ih (fun q hq => hf q (by simp [hq]))
      simp only [List.map_cons, List.sum_cons]
      linarith

lemma list_map_sum_mono (L : List PieceData) (f g : PieceData → ℝ)
    (hfg : ∀ p ∈ L, f p ≤ g p) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact le_rfl
  | cons p tl ih =>
      have hp : f p ≤ g p := hfg p (by simp)
      have htl : (tl.map f).sum ≤ (tl.map g).sum :=
        ih (fun q hq => hfg q (by simp [hq]))
      simp only [List.map_cons, List.sum_cons]
      linarith

lemma pieceChain_append {n : Counts} {b : Marks} {ps₁ ps₂ : List PieceData}
    {s t₁ T : Time} {x y₁ Y : ℤ} {q₁ q₂ : ℤ}
    (h₁ : PieceChain n b ps₁ s x t₁ y₁ q₁)
    (h₂ : PieceChain n b ps₂ t₁ y₁ T Y q₂) :
    PieceChain n b (ps₁ ++ ps₂) s x T Y (q₁ + q₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | @cons p ps s t x y q' hu hx hr ht ih =>
      have htail : PieceChain n b (ps ++ ps₂) p.v p.yout T Y (q' + q₂) := ih h₂
      have hcons := PieceChain.cons hu hx hr htail
      simpa only [List.cons_append, add_assoc] using hcons

lemma countP_isPart_eq_of_map {ps tmpls : List PieceData}
    (hmap : List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) ps =
      List.map (fun p => (p.u, p.v, p.U, p.V, p.j, p.isPart)) tmpls) :
    ps.countP (fun p => p.isPart) = tmpls.countP (fun t => t.isPart) := by
  have hcount := congrArg
    (fun L : List (Time × Time × Time × Time × ℕ × Bool) =>
      L.countP (fun t => match t with | (_, _, _, _, _, isp) => isp)) hmap
  rw [List.countP_map, List.countP_map] at hcount
  exact hcount

lemma pieceChain_yout_le_total {n : Counts} {b : Marks} {ps : List PieceData}
    {s t : Time} {x y q : ℤ} (h : PieceChain n b ps s x t y q)
    {p : PieceData} (hp : p ∈ ps) :
    |(p.yout : ℝ) - (y : ℝ)| ≤
      (ps.map (fun q' => |(q'.xin : ℝ) - (q'.yout : ℝ)|)).sum := by
  induction h with
  | @nil _s _x => simp at hp
  | @cons pc ps _s _t _x y _q' _hu _hx _hr ht ih =>
      have htail_disp := pieceChain_abs_disp ht
      have hhead_nonneg : 0 ≤ |(pc.xin : ℝ) - (pc.yout : ℝ)| := abs_nonneg _
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hp with rfl | hp'
      · rw [abs_sub_comm]
        linarith
      · have hih := ih hp'
        linarith

lemma list_sum_isPart_eq (L : List PieceData) (K : ℝ) :
    (L.map (fun p => if p.isPart then K else 0)).sum =
      ((L.countP (fun p => p.isPart) : ℕ) : ℝ) * K := by
  induction L with
  | nil => simp
  | cons p ps ih =>
      by_cases hp : p.isPart = true
      · have hcp := List.countP_cons_of_pos (p := fun q : PieceData => q.isPart)
          (l := ps) hp
        have hif : (if p.isPart then K else 0) = K := by simp [hp]
        simp only [List.map_cons, List.sum_cons]
        rw [hif, hcp]
        push_cast
        linarith [ih]
      · have hcp := List.countP_cons_of_neg (p := fun q : PieceData => q.isPart)
          (l := ps) hp
        have hif : (if p.isPart then K else 0) = 0 := by simp [hp]
        simp only [List.map_cons, List.sum_cons]
        rw [hif, hcp]
        linarith [ih]

lemma countP_isPart_tmpls_le_two {tL tR : PieceData} {mid : List PieceData}
    (hL : tL.isPart = true) (hR : tR.isPart = true)
    (hmid : ∀ t ∈ mid, t.isPart = false) :
    ((tL :: (mid ++ [tR])).countP (fun t => t.isPart)) ≤ 2 := by
  have hmid0 : mid.countP (fun t => t.isPart) = 0 := by
    apply List.countP_eq_zero.mpr
    intro t ht
    have h := hmid t ht
    simp [h]
  simp [List.countP_append, hL, hR, hmid0]

lemma countP_j_tmpls_le_four {tL tR : PieceData} {mid : List PieceData}
    (hcount : ∀ j : ℕ, (mid.countP (fun t => decide (t.j = j))) ≤ 2) (j : ℕ) :
    ((tL :: (mid ++ [tR])).countP (fun t => decide (t.j = j))) ≤ 4 := by
  have hL0 : ([tL].countP (fun t => decide (t.j = j))) ≤ 1 := by
    have h := List.countP_le_length (l := [tL])
      (p := fun t : PieceData => decide (t.j = j))
    simpa using h
  have hR0 : ([tR].countP (fun t => decide (t.j = j))) ≤ 1 := by
    have h := List.countP_le_length (l := [tR])
      (p := fun t : PieceData => decide (t.j = j))
    simpa using h
  have hmid2 := hcount j
  have hc_eq : ((tL :: (mid ++ [tR])).countP (fun t => decide (t.j = j))) =
      (([tL] ++ (mid ++ [tR])).countP (fun t => decide (t.j = j))) := rfl
  rw [hc_eq, List.countP_append, List.countP_append]
  have h2 : ((mid ++ [tR]).countP (fun t => decide (t.j = j))) =
      mid.countP (fun t => decide (t.j = j)) +
        [tR].countP (fun t => decide (t.j = j)) := List.countP_append
  omega

def errLevelConst (Ccnt : ℕ) (C₀ Kb a Kextra : ℝ) : ℝ :=
  (Ccnt : ℝ) * ((C₀ * Kb) * (gSum0 (qScale a) + gSum1 (qScale a) + 1)) +
    2 * Kextra + 1

lemma errLevelConst_pos {Ccnt : ℕ} {C₀ Kb a Kextra : ℝ}
    (hC₀ : 0 ≤ C₀) (hKb : 0 ≤ Kb) (ha : 0 < a) (hKextra : 0 ≤ Kextra) :
    0 < errLevelConst Ccnt C₀ Kb a Kextra := by
  have hS0 : 0 < gSum0 (qScale a) := gSum0_pos (qScale_lt_one ha)
  have hS1 : 0 ≤ gSum1 (qScale a) := gSum1_nonneg (qScale_pos ha)
  have hCcnt : (0 : ℝ) ≤ (Ccnt : ℝ) := Nat.cast_nonneg Ccnt
  have hM0 : 0 ≤ (Ccnt : ℝ) * ((C₀ * Kb) * (gSum0 (qScale a) + gSum1 (qScale a) + 1)) := by
    apply mul_nonneg hCcnt
    apply mul_nonneg (mul_nonneg hC₀ hKb)
    linarith
  unfold errLevelConst
  linarith

/-- Level-wise bound on Eraw sum given per-piece Eraw upper bound and level
BLfun bounds by Kb * qScale a ^ k. -/
lemma chain_E_sum_le (ps : List PieceData) (Eraw : PieceData → ℝ)
    (BLfun : ℕ → ℝ) (J Ccnt : ℕ) (C₀ A Llog Kextra Kb a : ℝ)
    (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hLlog : 0 ≤ Llog) (hKextra : 0 ≤ Kextra)
    (hKb : 0 ≤ Kb) (ha : 0 < a)
    (hlvl : ∀ p ∈ ps, p.j ≤ J)
    (hcount_j : ∀ j, (ps.countP (fun p => decide (p.j = j))) ≤ Ccnt)
    (hcount_part : (ps.countP (fun p => p.isPart)) ≤ 2)
    (hBL0 : ∀ k, 0 ≤ BLfun k)
    (hBL : ∀ k, k ≤ J → BLfun k ≤ Kb * (qScale a) ^ k)
    (hE_le : ∀ p ∈ ps, Eraw p ≤
      penMaxLevel C₀ A Llog p.j * BLfun p.j + (if p.isPart then Kextra else 0)) :
    ((ps.map Eraw).sum) ≤ errLevelConst Ccnt C₀ Kb a Kextra * (A + Llog + 1) := by
  have hq2 : 0 < qScale a := qScale_pos ha
  have hq21 : qScale a < 1 := qScale_lt_one ha
  have hsplit_sum : ((ps.map Eraw).sum) ≤
      ((ps.map (fun p => penMaxLevel C₀ A Llog p.j * BLfun p.j)).sum) +
        ((ps.map (fun p => if p.isPart then Kextra else 0)).sum) := by
    have h1 := list_map_sum_mono ps Eraw
      (fun p => penMaxLevel C₀ A Llog p.j * BLfun p.j +
        (if p.isPart then Kextra else 0)) hE_le
    rw [list_map_sum_add] at h1
    exact h1
  have hE1_le := list_sum_le_count_mul_level ps
    (fun p => penMaxLevel C₀ A Llog p.j * BLfun p.j)
    (fun k => penMaxLevel C₀ A Llog k * BLfun k) J Ccnt
    hlvl (fun k => mul_nonneg (penMaxLevel_nonneg hC₀ hA hLlog k) (hBL0 k))
    hcount_j (fun p _ => le_rfl)
  have hsum_h : (∑ k ∈ Finset.range (J + 1), penMaxLevel C₀ A Llog k * BLfun k) ≤
      (C₀ * Kb) * ((gSum0 (qScale a) + gSum1 (qScale a) + 1) * (A + Llog + 1)) := by
    have hpoint : ∀ k ∈ Finset.range (J + 1),
        penMaxLevel C₀ A Llog k * BLfun k ≤
          (C₀ * Kb) * ((A + (k : ℝ) + Llog) * (qScale a) ^ k) := by
      intro k hk
      have hkJ : k ≤ J := by simpa using hk
      have hpm := penMaxLevel_nonneg (A := A) (Llog := Llog) hC₀ hA hLlog k
      have hbk := hBL k hkJ
      have hmul := mul_le_mul_of_nonneg_left hbk hpm
      calc penMaxLevel C₀ A Llog k * BLfun k
          ≤ penMaxLevel C₀ A Llog k * (Kb * (qScale a) ^ k) := hmul
        _ = (C₀ * Kb) * ((A + (k : ℝ) + Llog) * (qScale a) ^ k) := by
            unfold penMaxLevel
            ring
    have hsum_le := Finset.sum_le_sum hpoint
    rw [← Finset.mul_sum] at hsum_le
    have hgeom := level_geom_sum_le hq2 hq21 (hA := hA) (L := Llog) hLlog J
    have hmulgeom := mul_le_mul_of_nonneg_left hgeom
      (mul_nonneg hC₀ hKb)
    exact le_trans hsum_le hmulgeom
  have hpart_eq := list_sum_isPart_eq ps Kextra
  have hpart_le : ((ps.map (fun p => if p.isPart then Kextra else 0)).sum) ≤
      2 * Kextra := by
    rw [hpart_eq]
    have hcr : ((ps.countP (fun p => p.isPart) : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast hcount_part
    have hm := mul_le_mul_of_nonneg_right hcr hKextra
    linarith
  have hcnt_mul := mul_le_mul_of_nonneg_left hsum_h (Nat.cast_nonneg Ccnt)
  have hM0 : 0 ≤ (Ccnt : ℝ) * ((C₀ * Kb) *
      (gSum0 (qScale a) + gSum1 (qScale a) + 1)) := by
    apply mul_nonneg (Nat.cast_nonneg Ccnt)
    apply mul_nonneg (mul_nonneg hC₀ hKb)
    have hS0 : 0 ≤ gSum0 (qScale a) := (gSum0_pos hq21).le
    have hS1 : 0 ≤ gSum1 (qScale a) := gSum1_nonneg hq2
    linarith
  have hbase : (1 : ℝ) ≤ A + Llog + 1 := by linarith
  have habs_mul := mul_le_mul_of_nonneg_left hbase
    (by linarith : (0 : ℝ) ≤ 2 * Kextra + 1)
  unfold errLevelConst
  linarith

end PhysicalModulus

end TetrominoDeposition.Cell
