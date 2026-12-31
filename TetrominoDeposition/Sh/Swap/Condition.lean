/- Le Chen. J1–J3. Recover laws at each fixed pair, including distinct cuts. -/
module

public import TetrominoDeposition.Sh.AnchorExchangeTarget
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Space

variable {M : Space} {T : ℝ} {G : Set Pairs}

structure Preserves (M : Space) (T : ℝ) (G : Set Pairs) (Q : Measure Pairs) : Prop where
  full : ∀ᵐ z ∂Q, z ∈ G
  swap : ∀ b, MeasurePreserving (M.swap T b) Q Q
  fill : ∀ b, MeasurePreserving (uncurry (M.fill T b)) (Q.prod M.fresh) Q
  fresh_view : ∀ b, ∀ᵐ w ∂Q.prod M.fresh,
    view M.C T (M.fill T b w.1 w.2) = Cell.fillAt b (view M.C T w.1) (values w.2)

lemma pair_law (o : Cut × Cut) :
    ∃ τ : Measure Cut, IsProbabilityMeasure τ ∧ (τ.prod τ) {o} ≠ 0 := by
  let τ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac o.1 + Measure.dirac o.2)
  have hi : IsProbabilityMeasure τ := by
    constructor
    simp only [τ,smul_apply,smul_eq_mul,add_apply,measure_univ,one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have h1 : τ {o.1} ≠ 0 := by
    simp [τ]
  have h2 : τ {o.2} ≠ 0 := by
    simp [τ]
  refine ⟨τ,hi,?_⟩
  rw [show ({o} : Set (Cut × Cut)) = {o.1} ×ˢ {o.2} by simp,Measure.prod_prod]
  exact mul_ne_zero h1 h2

lemma at_pair (hm : IsProbabilityMeasure M.μ) (op : Operations M.C T G (M.swap T) (M.fill T))
    (laws : ∀ τ, IsProbabilityMeasure τ →
      OperationLaws M.C T G (M.swap T) (M.fill T) M.μ τ) (o : Cut × Cut) :
    Preserves M T G (M.fixed o) := by
  obtain ⟨τ,ht,hpos⟩ := pair_law o
  let Q := Ordered.jointLaw τ M.μ
  let E : Set Pairs := {o} ×ˢ univ
  let a := (τ.prod τ) {o}
  have ha : a ≠ ∞ := measure_ne_top _ _
  have he : MeasurableSet E := (measurableSet_singleton o).prod MeasurableSet.univ
  have hq : a⁻¹ • Q.restrict E = M.fixed o := by
    unfold E Q Ordered.jointLaw
    rw [← Measure.restrict_prod_eq_prod_univ,Measure.restrict_singleton,
      Measure.prod_smul_left,smul_smul,ENNReal.inv_mul_cancel hpos ha,one_smul]
    rfl
  have : IsProbabilityMeasure M.fresh := by unfold fresh; infer_instance
  have hf : a⁻¹ • (Q.prod M.fresh).restrict (E ×ˢ univ) = (M.fixed o).prod M.fresh := by
    rw [← Measure.restrict_prod_eq_prod_univ,← Measure.prod_smul_left,hq]
  have L := laws τ ht
  constructor
  · rw [← hq]
    exact Measure.ae_smul_measure (ae_restrict_of_ae L.full) _
  · intro b
    have eq : M.swap T b ⁻¹' E = E := by
      ext z
      simp [E,(op.cuts b z z.2).1]
    have h := ((L.swap_law b).restrict_preimage he).smul_measure a⁻¹
    rw [eq,← show Q = Ordered.jointLaw τ M.μ from rfl,hq] at h
    exact h
  · intro b
    have eq : uncurry (M.fill T b) ⁻¹' E = E ×ˢ univ := by
      ext z
      simp [E,uncurry,(op.cuts b z.1 z.2).2]
    have h := ((L.fill_law b).restrict_preimage he).smul_measure a⁻¹
    rw [eq] at h
    rw [← hf,← hq]
    exact h
  · intro b
    rw [← hf]
    exact Measure.ae_smul_measure (ae_restrict_of_ae (L.fresh b)) _

end Space

end TetrominoDeposition.Sh.Swap
