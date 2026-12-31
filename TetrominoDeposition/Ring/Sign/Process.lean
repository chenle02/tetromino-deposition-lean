/-
Le Chen. The two rings driven by the ticks of the smaller one, and the law of the anchors of
the larger ring. For T:ring-sign, Step 2: Book, Chapter 13.
-/
module

public import TetrominoDeposition.Ring.Sign.Tick
public import TetrominoDeposition.Ring.Sign.Adapted
public import TetrominoDeposition.Ring.UnitSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Ring.Sign

open Graphical EveryJar

variable {L : ℕ}

/-- One tick for the smaller ring: a slot among L+1 and a letter. -/
abbrev Tick (L : ℕ) := Fin (L+1) × Letter L

/-- The scores of the two rings and the right end of the interval. -/
abbrev State (L : ℕ) := (ZMod L → ℤ) × (ZMod (L+1) → ℤ) × ℤ

lemma window_unique {r a a' : ℤ} {M : ℕ} (h : r - M < a ∧ a ≤ r) (h' : r - M < a' ∧ a' ≤ r)
    (e : (a : ZMod M) = a') : a = a' := by
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at e
  obtain ⟨t, ht⟩ := e
  have : t = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · have : (M:ℤ) * t ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have : (M:ℤ) * 1 ≤ M * t := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  subst this
  omega

variable [NeZero L]

/-- The representative of the site i among r-L, ..., r-1. -/
def lift (r : ℤ) (i : ZMod L) : ℤ := r - L + ((i - (r : ZMod L)).val : ℤ)

lemma lift_cast (r : ℤ) (i : ZMod L) : ((lift r i : ℤ) : ZMod L) = i := by
  simp [lift]

lemma lift_mem (r : ℤ) (i : ZMod L) : r - L ≤ lift r i ∧ lift r i < r := by
  have := ZMod.val_lt (i - (r : ZMod L))
  unfold lift
  omega

/-- The anchor of the larger ring: the common one, or the threshold itself. -/
def spot (r : ℤ) (u : Fin (L+1)) (i : ZMod L) : ℤ := if u = Fin.last L then r else lift r i

lemma spot_mem (r : ℤ) (u : Fin (L+1)) (i : ZMod L) :
    r - (L+1 : ℕ) < spot r u i ∧ spot r u i ≤ r := by
  have := lift_mem r i
  unfold spot
  split_ifs <;> push_cast <;> omega

lemma spot_turn {r : ℤ} {u : Fin (L+1)} {i : ZMod L} :
    ((spot r u i : ℤ) : ZMod (L+1)) = r ↔ u = Fin.last L := by
  constructor
  · intro h
    have := window_unique (spot_mem r u i) ⟨by push_cast; omega, le_rfl⟩ h
    by_contra hu
    have h' := lift_mem r i
    simp only [spot, hu, ite_false] at this
    omega
  · rintro rfl
    simp [spot]

/-- The letter of the larger ring. -/
def common (s : State L) (x : Tick L) : Letter (L+1) :=
  ((spot (turn s.1 s.2.2 x.2.2) x.1 x.2.1 : ℤ), x.2.2)

lemma uniform_point {M : ℕ} [NeZero M] (y : ZMod M) :
    uniformOn (univ : Set (ZMod M)) {y} = (M : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, ZMod.card, one_div]

lemma letter_point {M : ℕ} [NeZero M] (μ : Measure Mark) [IsProbabilityMeasure μ] (y : ZMod M)
    (g : Mark) : letterLaw M μ {(y, g)} = (M : ℝ≥0∞)⁻¹ * μ {g} := by
  rw [letterLaw, ← singleton_prod_singleton, Measure.prod_prod, uniform_point]

/-- Given the past, the letter of the larger ring has the law of its launches. -/
theorem common_law (μ : Measure Mark) [IsProbabilityMeasure μ] (s : State L) :
    HasLaw (common s) (letterLaw (L+1) μ) (tickLaw L μ) := by
  have mc : Measurable (common s) := measurable_of_countable _
  refine ⟨mc.aemeasurable, Measure.ext_of_singleton fun ⟨y, g⟩ => ?_⟩
  rw [Measure.map_apply mc (measurableSet_singleton _), letter_point]
  let r := turn s.1 s.2.2 g
  have L0 : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne L
  by_cases hy : y = (r : ZMod (L+1))
  · have e : common s ⁻¹' {(y, g)} = {Fin.last L} ×ˢ (univ ×ˢ {g}) := by
      ext ⟨u, i, g'⟩
      simp only [mem_preimage, mem_singleton_iff, common, Prod.mk.injEq, mem_prod, mem_univ,
        true_and]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨spot_turn.mp (h.trans hy), rfl⟩
      · rintro ⟨h, rfl⟩
        exact ⟨(spot_turn.mpr h).trans hy.symm, rfl⟩
    rw [e, tickLaw, letterLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
      uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
  · let a : ℤ := r - (L+1 : ℕ) + ((y - (r : ZMod (L+1))).val : ℤ)
    have hv := ZMod.val_lt (y - (r : ZMod (L+1)))
    have hv₀ : 0 < (y - (r : ZMod (L+1))).val := Nat.pos_of_ne_zero fun h =>
      hy (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h))
    have ha : r - (L+1 : ℕ) < a ∧ a < r := by unfold a; omega
    have ea : (a : ZMod (L+1)) = y := by
      unfold a
      rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
        ZMod.natCast_zmod_val]
      ring
    have e : common s ⁻¹' {(y, g)} = {Fin.last L}ᶜ ×ˢ ({(a : ZMod L)} ×ˢ {g}) := by
      ext ⟨u, i, g'⟩
      simp only [mem_preimage, mem_singleton_iff, common, Prod.mk.injEq, mem_prod,
        mem_compl_iff]
      constructor
      · rintro ⟨h, rfl⟩
        have h₁ := window_unique (spot_mem r u i) ⟨ha.1, ha.2.le⟩ (h.trans ea.symm)
        have hu : u ≠ Fin.last L := by
          rintro rfl
          simp only [spot, ite_true] at h₁
          omega
        simp only [spot, hu, ite_false] at h₁
        exact ⟨hu, by rw [← h₁, lift_cast], rfl⟩
      · rintro ⟨hu, rfl, rfl⟩
        refine ⟨?_, rfl⟩
        have h₂ := lift_mem r (a : ZMod L)
        have h₁ : lift r (a : ZMod L) = a := by
          have := window_unique (M := L) (r := r - 1) (a := lift r (a : ZMod L)) (a' := a)
            ⟨by omega, by omega⟩ ⟨by push_cast at ha; omega, by omega⟩ (lift_cast r _)
          exact this
        simp only [spot, hu, ite_false]
        change ((lift r (a : ZMod L) : ℤ) : ZMod (L+1)) = y
        rw [h₁, ea]
    have hcount : Measure.count ({Fin.last L}ᶜ : Set (Fin (L+1))) = L := by
      rw [Measure.count_apply_finite _ (toFinite _)]
      simp [Finset.card_compl, ← Finset.coe_singleton, ← Finset.coe_compl]
    rw [e, tickLaw, letterLaw, Measure.prod_prod, Measure.prod_prod, uniform_point,
      uniformOn_univ, hcount, Fintype.card_fin, ← mul_assoc, div_eq_mul_inv]
    congr 1
    rw [mul_right_comm, ENNReal.mul_inv_cancel L0 (ENNReal.natCast_ne_top L), one_mul]

/-- The new interval after a common launch at a. -/
def nextCut (η : ZMod L → ℤ) (k : ℤ) (g : Mark) (a : ℤ) : ℤ := by
  classical
  exact if h : ∃ k' : ℤ, ∀ (ξ : ZMod (L+1) → ℤ) (b : ℤ), Cut k η ξ b →
      Cut k' (pullBack η ((a : ZMod L), g)) (pullBack ξ ((a : ZMod (L+1)), g)) b
    then h.choose else k

omit [NeZero L] in
lemma nextCut_spec {η : ZMod L → ℤ} {k : ℤ} {g : Mark} {a : ℤ}
    (h : ∃ k' : ℤ, ∀ (ξ : ZMod (L+1) → ℤ) (b : ℤ), Cut k η ξ b →
      Cut k' (pullBack η ((a : ZMod L), g)) (pullBack ξ ((a : ZMod (L+1)), g)) b)
    {ξ : ZMod (L+1) → ℤ} {b : ℤ} (hk : Cut k η ξ b) :
    Cut (nextCut η k g a) (pullBack η ((a : ZMod L), g)) (pullBack ξ ((a : ZMod (L+1)), g)) b := by
  unfold nextCut
  rw [dite_eq_left h]
  exact h.choose_spec ξ b hk

/-- One tick: the smaller ring skips it when the slot is the last one. -/
def move (s : State L) (x : Tick L) : State L :=
  if x.1 = Fin.last L then (s.1, pullBack s.2.1 (common s x), s.2.2)
  else (pullBack s.1 x.2, pullBack s.2.1 (common s x),
    nextCut s.1 s.2.2 x.2.2 (lift (turn s.1 s.2.2 x.2.2) x.2.1))

omit [NeZero L] in
lemma move_large (s : State L) (x : Tick L) : (move s x).2.1 = pullBack s.2.1 (common s x) := by
  unfold move
  split_ifs <;> rfl

/-- The comparison at a state. -/
def Holds (s : State L) (b : ℤ) : Prop := Cut s.2.2 s.1 s.2.1 b

theorem move_holds (hc : CutChoice) {s : State L} {x : Tick L} {b : ℤ}
    (hw : Landing.width x.2.2 < L) (h : Holds s b) : Holds (move s x) b := by
  unfold move
  split_ifs with hx
  · exact extra_tick h _
  · have hl := lift_mem (turn s.1 s.2.2 x.2.2) x.2.1
    have := nextCut_spec (common_tick hc s.1 s.2.2 hw hl.1 hl.2) h
    rw [lift_cast] at this
    simp only [Holds, common, spot, hx, ite_false]
    exact this

/-- The state after a word of ticks. -/
def after (s : State L) (l : List (Tick L)) : State L := l.foldl move s

omit [NeZero L] in
lemma after_snoc (s : State L) (l : List (Tick L)) (x : Tick L) :
    after s (l ++ [x]) = move (after s l) x := by simp [after]

omit [NeZero L] in
lemma after_past (s : State L) (w : ℕ → Tick L) (n : ℕ) :
    after s (past w (n+1)) = move (after s (past w n)) (w n) := by
  rw [past_succ, after_snoc]

omit [NeZero L] in
/-- The smaller ring has the scores of the letters it keeps. -/
lemma after_small (s : State L) (w : ℕ → Tick L) (n : ℕ) :
    (after s (past w n)).1 = pullWord s.1 (keptPrefix w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [after_past, move]
    by_cases h : (w n).1 = Fin.last L
    · simp [h, ih, keptPrefix, List.range_succ, List.filter_append]
    · simp only [h, ite_false, ih, keptPrefix, List.range_succ, List.filter_append, List.map_append]
      rw [show List.filter (fun i => decide ((w i).1 ≠ Fin.last L)) [n] = [n] by simp [h]]
      exact (pullWord_snoc _ _ _).symm

omit [NeZero L] in
/-- The larger ring has the scores of all its letters. -/
lemma after_large (s : State L) (w : ℕ → Tick L) (n : ℕ) :
    (after s (past w n)).2.1 =
      pullWord s.2.1 ((List.range n).map fun i => common (after s (past w i)) (w i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [after_past, move_large, ih, List.range_succ, List.map_append]
    exact (pullWord_snoc _ _ _).symm

end TetrominoDeposition.Ring.Sign
