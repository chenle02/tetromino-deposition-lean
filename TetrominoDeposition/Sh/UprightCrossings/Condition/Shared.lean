/-
Le Chen. T:sh-order, I13e–g. The density is paid once for the entire family of clocks.
Book, Chapter 20. Adapts Sh.AnchorCrossings.Condition.Shared.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Condition.Density
public import TetrominoDeposition.Shells.Lines.Systems

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Graphical Shells Shells.Insertion Shells.Lines
open Cell (AxisZ Tag)
open Shells.Diameter (Region)
open Shells.Common (plant blank blank_regular blank_quiet plant_spec point_added QuietEnds)

namespace BoxLaw

variable {R Q : Region} {U : Clock → Seed → Points} {f : Clock → Seed → Clock}
  {μ : Measure AxisZ} {A : Set AxisZ}

lemma on_core (h : Change R U f) (hl : Q.lo ≤ R.lo) (hr : R.hi ≤ Q.hi)
    (hs : R.sites ⊆ Q.sites) : Change Q U f := by
  refine ⟨h.meas,fun X Y e => h.reads X Y ?_,?_,h.distinct,h.adds,h.stays⟩
  · exact fun t ht z hz => e t ⟨hl.trans ht.1,ht.2.trans hr⟩ z (hs hz)
  · refine fun X x => ⟨(h.inside X x).1,fun p hp => ?_⟩
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (h.inside X x).2 p hp
    exact ⟨⟨hl.trans_lt h₁,h₂.trans_le hr⟩,hs h₃⟩

/-- The marginal suffices for almost sure success. For the joint density
use the independent common record in Coupled.split through Coupled.change. -/
lemma shared {ι : Type} [Fintype ι] {Θ : Measure (ι → Clock)}
    (h : Change Q U f) (hΘ : Coupled Θ μ Q)
    (hd : ∀ θ : Measure Clock, θ.map Subtype.val = μ →
      (θ.prod (uniforms Unit)).map (uncurry f) ≤ (μ A)⁻¹ • θ ∧
      ∀ᵐ w ∂θ.prod (uniforms Unit), Adds (U w.1 w.2) w.1 (f w.1 w.2) ∧ (f w.1 w.2).1 ∈ A) :
    (∀ᵐ w ∂Θ.prod (uniforms Unit), ∀ i, Adds (U (w.1 i) w.2) (w.1 i) (f (w.1 i) w.2) ∧
      (f (w.1 i) w.2).1 ∈ A) ∧
    (Θ.prod (uniforms Unit)).map (fun w i => f (w.1 i) w.2) ≤ (μ A)⁻¹ • Θ := by
  refine ⟨ae_all_iff.mpr fun i => ?_,(hΘ.change h (ρ := uniforms Unit) (K := (μ A)⁻¹)
    fun θ hθ => ⟨(hd θ hθ).1,(hd θ hθ).2.mono fun _ h => h.1⟩).2⟩
  have hi : Measurable (fun Z : ι → Clock => Z i) := measurable_pi_apply i
  have hθ : (Θ.map (fun Z => Z i)).map Subtype.val = μ := by
    rw [Measure.map_map measurable_subtypeVal hi]
    exact hΘ.marginal i
  have he : (Θ.prod (uniforms Unit)).map (Prod.map (fun Z => Z i) id) =
      (Θ.map (fun Z => Z i)).prod (uniforms Unit) := by
    rw [← Measure.map_prod_map _ _ hi measurable_id,Measure.map_id]
  have ha := (hd _ hθ).2
  rw [← he] at ha
  exact ae_of_ae_map (hi.prodMap measurable_id).aemeasurable ha

end BoxLaw

end TetrominoDeposition.Sh.Upright.Crossing
