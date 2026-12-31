module

public import TetrominoDeposition.Ordered.ChangeTarget
public import TetrominoDeposition.Ordered.Refill
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F A : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace A]
  {J b : ℕ} {ρ : Measure A}
  {P m : Measure Ω} {ν : Measure F} {w : Weights Ω} {B : Blocks Ω F J b}
  {U : Set Ω} {C q θ : ℝ}

open scoped ENNReal

variable {r : Radius Ω F} {d : Attempt Ω A} [IsProbabilityMeasure ρ]

lemma measurable_chance {S : Set (Ω × A)} (hs : MeasurableSet S) :
    Measurable (chance ρ S) := measurable_measure_prodMk_left hs

lemma AttemptLaws.guard_bound (h : AttemptLaws P ν ρ w U C q r d) (hq : 0 < q) :
    P (d.guardTest ρ q)ᶜ ≤ (1 + ENNReal.ofReal (C / q)) * P d.guardᶜ := by
  let leak := chance ρ (d.output ⁻¹' d.guardᶜ)
  have hm := h.guard_meas.compl.preimage h.output_meas
  have hi : (∫⁻ x, leak x ∂P) ≤ ENNReal.ofReal C * P d.guardᶜ := by
    have hp := h.density d.guardᶜ
    rw [Measure.map_apply h.output_meas h.guard_meas.compl, Measure.prod_apply hm] at hp
    exact hp
  have hb := meas_ge_le_lintegral_div (μ := P) (measurable_chance (ρ := ρ) hm).aemeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  have hs : (d.guardTest ρ q)ᶜ ⊆ d.guardᶜ ∪ {x | ENNReal.ofReal q ≤ leak x} := by
    intro x hx
    by_cases hx' : x ∈ d.guard
    · have hn : ¬ leak x ≤ ENNReal.ofReal q := fun hz => hx ⟨hx', hz⟩
      exact Or.inr (not_le.mp hn).le
    · exact Or.inl hx'
  apply (measure_mono hs).trans
  apply (measure_union_le _ _).trans
  rw [add_mul, one_mul]
  apply add_le_add le_rfl
  refine hb.trans ((ENNReal.div_le_div_right hi _).trans_eq ?_)
  rw [ENNReal.ofReal_div_of_pos hq, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

variable [IsProbabilityMeasure ν]

lemma safe_meas (h : FixedLaws P ν w r) : MeasurableSet (safe ν r) :=
  (measurable_measure_prodMk_left (ν := ν)
    ((h.shell_meas.diff h.joint_meas).preimage h.fill_law.measurable)) (measurableSet_singleton 0)

omit [IsProbabilityMeasure ρ] in
lemma AttemptLaws.pass_meas (h : AttemptLaws P ν ρ w U C q r d) (hf : FixedLaws P ν w r) :
    MeasurableSet (d.pass ν r) :=
  ((safe_meas hf).preimage h.output_meas).inter ((h.guard_meas.preimage h.output_meas).inter
    (h.arrays_meas.preimage (measurable_fst.prodMk h.output_meas)))

lemma AttemptLaws.exterior_meas (h : AttemptLaws P ν ρ w U C q r d) (hf : FixedLaws P ν w r) :
    MeasurableSet (d.exterior ν ρ q r) :=
  (h.outer_meas.inter h.guard_meas).inter
    (measurableSet_le measurable_const (measurable_chance (h.pass_meas hf)))

end TetrominoDeposition.Ordered
