/-
Le Chen. T:sh-order, I11c. Pull the conditional distribution back to the input and the seed.
Book, Chapter 20. Adapts Shells.Common.DrawMass.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Supply
public import TetrominoDeposition.Shells.Common.DrawMass

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Insertion
open Common (source single actual)
variable {Ω : Type*} [MeasurableSpace Ω] {D : Model Ω}
  {read : Reader} {k : Request → Rule} {u : ℝ} {q : Request} {E H : Set AxisZ}

lemma fixed_props (hf : FiniteChanges D.P D.f D.μ read k (single q)) (u : ℝ) :
    Measurable (actual read k q u) ∧
    (D.μ.prod (uniforms Unit)).map (actual read k q u) =
      ProbabilityTheory.cond D.μ (SuccessAt read q (u,0)) ∧
    ∀ᵐ w ∂D.P.prod (uniforms Unit),
      Correct read (single q) (source u) Finset.univ (D.f w.1)
        (draw read k (single q) (source u) (D.f w.1) w.2) := by
  obtain ⟨hl,hc⟩ := hf.2 (source u) Finset.univ
    (fun i _ j _ hn => (hn (Subsingleton.elim i j)).elim)
  have he : jointEvent read (single q) (source u) Finset.univ = SuccessAt read q (u,0) := by
    ext X
    simp [jointEvent,single,source]
  refine ⟨(hf.1.2.2.1 Finset.univ).2.comp (measurable_prodMk_left (x := source u)),?_,hc⟩
  rw [← he]
  exact hl.2.2.2.1

lemma drawn_failure {ξ : ℝ} (hf : FiniteChanges D.P D.f D.μ read k (single q))
    (ha : MeasurableSet (SuccessAt read q (u,0))) (hH : MeasurableSet H)
    (he : SuccessAt read q (u,0) =ᵐ[D.μ] E) (hm : 0 < D.μ.real E)
    (hp : D.μ.real (E \ H) ≤ ξ/2 * D.μ.real E) :
    (D.μ.prod (uniforms Unit)).real (actual read k q u ⁻¹' Hᶜ) ≤ ξ/2 := by
  obtain ⟨hF,hf',_⟩ := fixed_props hf u
  have he' : (SuccessAt read q (u,0) ∩ Hᶜ) =ᵐ[D.μ] E \ H := by
    apply eventuallyEqSet_iff.mpr
    filter_upwards [eventuallyEqSet_iff.mp he] with X hx
    exact and_congr hx Iff.rfl
  rw [measureReal_def,← Measure.map_apply hF hH.compl,hf',ProbabilityTheory.cond_apply ha,
    measure_congr he,measure_congr he',ENNReal.toReal_mul,ENNReal.toReal_inv]
  change (D.μ.real E)⁻¹ * D.μ.real (E \ H) ≤ ξ/2
  rw [inv_mul_le_iff₀ hm,mul_comm]
  exact hp

lemma same_failure {T : Set (AxisZ × Seeds Unit)}
    {F : AxisZ × Seeds Unit → AxisZ} {ξ : ℝ}
    (ht : MeasurableSet T) (hm : Measurable F) (hH : MeasurableSet H)
    (he : ∀ᵐ w ∂D.P.prod (uniforms Unit),
      (D.f w.1,w.2) ∈ T ↔ F (D.f w.1,w.2) ∉ H)
    (hp : (D.μ.prod (uniforms Unit)).real (F ⁻¹' Hᶜ) ≤ ξ/2) :
    (D.μ.prod (uniforms Unit)).real T ≤ ξ/2 := by
  have h := D.pres.prod (MeasurePreserving.id (uniforms Unit))
  refine le_trans (le_of_eq ?_) hp
  unfold Measure.real
  rw [← h.measure_preimage ht.nullMeasurableSet,
    ← h.measure_preimage (hm hH.compl).nullMeasurableSet]
  exact congrArg ENNReal.toReal (measure_congr (eventuallyEqSet_iff.mpr he))

end TetrominoDeposition.Sh.A3
