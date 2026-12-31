/-
A uniform time grid turns a count record into a field of independent
increments indexed by (anchor, bin). Distinct bins at a repeated anchor
still give independent variables. No assumption on conditional timestamps.
-/
module

public import TetrominoDeposition.Graphical.Regular

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal

namespace TetrominoDeposition.Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

def tick (s r : Time) (i : ℕ) := s + i * r

@[simp] lemma tick_zero (s r : Time) : tick s r 0 = s := by simp [tick]

lemma tick_succ (s r : Time) (i : ℕ) : tick s r (i+1) = tick s r i + r := by
  simp [tick, add_mul, add_assoc]

lemma tick_mono (s r : Time) : Monotone (tick s r) := by
  intro i j h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) bot_le)

def binCount (N : Ω → Counts) (s r : Time) (p : ℤ × ℕ) :=
  delta N p.1 (tick s r p.2) (tick s r (p.2+1))

lemma bin_meas (h : Clocks P N) (s r : Time) (p : ℤ × ℕ) :
    Measurable (binCount N s r p) := delta_meas h _ _ _

theorem bins_indep (h : Clocks P N) (s r : Time) :
    iIndepFun (binCount N s r) P := by
  let X (a : ℤ) (i : ℕ) := binCount N s r (a,i)
  refine iIndepFun_uncurry' (X := X) (fun _ _ => bin_meas h _ _ _) ?_
    (fun a => (h.2.2.2.1 a).nat (tick_mono s r))
  refine h.2.2.1.comp (fun _ y i => y (tick s r (i+1)) - y (tick s r i)) ?_
  exact fun _ => Measurable.of_eval fun _ =>
    (measurable_pi_apply _).sub (measurable_pi_apply _)

def occupied (N : Ω → Counts) (s r : Time) (p : ℤ × ℕ) : Set Ω :=
  binCount N s r p ⁻¹' {k | k ≠ 0}

def allHit (N : Ω → Counts) (s r : Time) (F : Finset (ℤ × ℕ)) :=
  ⋂ p ∈ F, occupied N s r p

lemma hit_factor (h : Clocks P N) (s r : Time) (F : Finset (ℤ × ℕ)) :
    P (allHit N s r F) = ∏ p ∈ F, P (occupied N s r p) :=
  iIndepFun_iff_measure_inter_preimage_eq_mul.mp (bins_indep h s r) F
    (sets := fun _ => {k | k ≠ 0}) fun _ _ => (to_countable _).measurableSet

lemma hit_insert (h : Clocks P N) (s r : Time) {F : Finset (ℤ × ℕ)} {p : ℤ × ℕ}
    (hp : p ∉ F) :
    P.real (allHit N s r (insert p F)) ≤ P.real (allHit N s r F) * r := by
  have hb : P.real (occupied N s r p) ≤ r := by
    unfold occupied binCount
    rw [tick_succ]
    exact delta_nonzero h _ _ _
  rw [measureReal_def, hit_factor h, Finset.prod_insert hp, ← hit_factor h,
    ENNReal.toReal_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hb ENNReal.toReal_nonneg

lemma measurable_occupied (h : Clocks P N) (s r : Time) (p : ℤ × ℕ) :
    MeasurableSet (occupied N s r p) :=
  (bin_meas h s r p) (to_countable _).measurableSet

end TetrominoDeposition.Graphical
