module

public import TetrominoDeposition.Ordered.Average
public import TetrominoDeposition.Ordered.Moment
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] {J b : ℕ}
  {P m : Measure Ω} {ν : Measure F} {w : Weights Ω} {B : Blocks Ω F J b}
  {U : Set Ω} {K θ : ℝ}


lemma BlockLaws.discount_int (h : BlockLaws P ν w B U K) (ht : 1 < θ)
    (a : Fin J → Fin b) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (B.discount θ a) μ := by
  apply int_of_le _ (fun x => (B.discount_pos ht a x).le) (B.discount_le ht a)
  apply Finset.measurable_prod
  intro i _
  exact (Measurable.ite (h.trial_meas i (a i)) measurable_const measurable_const).inv

lemma BlockLaws.select_discount (h : BlockLaws P ν w B U K)
    (m : Measure Ω) [IsFiniteMeasure m] (hb : 0 < b) (ht : 1 < θ) :
    ∃ a : Fin J → Fin b, (∫ x in U, B.discount θ a x ∂m) ≤
      Real.exp (-((1 - θ⁻¹)/2) * J) * m.real univ := by
  let _ : NeZero b := ⟨hb.ne'⟩
  let E := Real.exp (-((1 - θ⁻¹)/2) * J)
  have hi (a : Fin J → Fin b) (_ : a ∈ Finset.univ) :
      Integrable (B.discount θ a) (m.restrict U) := h.discount_int ht a _
  have hh : (∑ a, ∫ x in U, B.discount θ a x ∂m) ≤
      ∑ _ : Fin J → Fin b, E * m.real univ := by
    rw [← integral_finsetSum _ hi]
    have he : 0 ≤ E := (Real.exp_pos _).le
    calc
      _ ≤ ∫ _ in U, (b : ℝ)^J * E ∂m := by
        apply integral_mono_ae (integrable_finsetSum _ hi) (integrable_const _)
        filter_upwards [ae_restrict_mem h.typical] with x hx
        exact B.average hb ht x (h.frequent x hx)
      _ ≤ ∫ _ : Ω, (b : ℝ)^J * E ∂m :=
        integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun _ => by positivity) (integrable_const _)
      _ = _ := by
        rw [integral_const, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        ring
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hh
  exact ⟨a, ha⟩

lemma BlockLaws.select_fixed (h : BlockLaws P ν w B U K) (a : Fin J → Fin b) :
    ∀ r ∈ B.select a, FixedLaws P ν w r := by
  intro r hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact h.fixed i (a i)

lemma BlockLaws.select_nested (h : BlockLaws P ν w B U K) (a : Fin J → Fin b) :
    (B.select a).Pairwise Nested := by
  rw [Blocks.select, List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact h.nested _ _ hij _ _

omit [MeasurableSpace Ω] in
lemma first_none {rs : List (Radius Ω F)} {x : Ω} (h : first ν rs x = none) :
    ∀ r ∈ rs, x ∉ good ν r := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [first] at h
    split at h
    · contradiction
    · exact List.forall_mem_cons.mpr ⟨by assumption, ih h⟩

omit [MeasurableSpace Ω] in
lemma Blocks.score_mul {x : Ω} (B : Blocks Ω F J b) (a : Fin J → Fin b)
    (ht : 1 < θ) (hx : x ∉ stopped ν (B.select a)) :
    B.score ν θ a Finset.univ x * B.discount θ a x = 1 := by
  have hn : first ν (B.select a) x = none := not_not.mp hx
  rw [Blocks.score, Blocks.discount, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  have hg := first_none hn _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  rw [Blocks.step, ite_eq_right hg]
  exact mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one (B.one_le_gain ht i (a i) x)).ne'

end TetrominoDeposition.Ordered
