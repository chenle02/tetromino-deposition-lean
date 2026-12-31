/-
Le Chen. Tonelli form of the meeting lintegral over cuts (left side of
Family.MeetingIdentity), valid for jointly measurable s.meeting.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentity.PriceLintegral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

lemma meeting_cuts_tonelli {Ω : Type*} [MeasurableSpace Ω] (s : Sample Ω)
    (P : Measure Ω) [IsProbabilityMeasure P] (α : unitInterval) (N : ℝ)
    (hmeas : Measurable (Function.uncurry s.meeting)) :
    (∫⁻ ω, ∫⁻ o, ENNReal.ofReal (s.meeting o ω) ∂Exchange.cuts (α : ℝ) N ∂P) =
      ENNReal.ofReal (α : ℝ) *
        ∑' z : ℤ, ∫⁻ t in Set.Ioo (0:ℝ) N, ∫⁻ ω, ENNReal.ofReal (s.meeting (t, z) ω) ∂P ∂volume := by
  let μt : Measure ℝ := volume.restrict (Set.Ioo (0:ℝ) N)
  have hsection (t : ℝ) (z : ℤ) : Measurable (fun ω : Ω => ENNReal.ofReal (s.meeting (t, z) ω)) := by
    have hm : Measurable (fun ω : Ω => ((t, z), ω)) := by fun_prop
    exact hmeas.ennreal_ofReal.comp hm
  have hinner (ω : Ω) : (∫⁻ o, ENNReal.ofReal (s.meeting o ω) ∂Exchange.cuts (α : ℝ) N) =
      ENNReal.ofReal (α : ℝ) * ∫⁻ t, (∑' z : ℤ, ENNReal.ofReal (s.meeting (t, z) ω)) ∂μt := by
    have hF : Measurable (fun o : Cut => ENNReal.ofReal (s.meeting o ω)) := by
      have hm : Measurable (fun o : Cut => (o, ω)) := by fun_prop
      exact hmeas.ennreal_ofReal.comp hm
    exact cuts_lintegral (N := N) hF
  have hTjoint : Measurable (fun q : Ω × ℝ => ∑' z : ℤ, ENNReal.ofReal (s.meeting (q.2, z) q.1)) := by
    apply Measurable.tsum
    intro z
    have hm : Measurable (fun q : Ω × ℝ => ((q.2, z), q.1)) := by fun_prop
    exact hmeas.ennreal_ofReal.comp hm
  have hGmeas : Measurable (fun ω : Ω => ∫⁻ t, (∑' z : ℤ, ENNReal.ofReal (s.meeting (t, z) ω)) ∂μt) :=
    Measurable.lintegral_prod_right hTjoint
  have step1 : (∫⁻ ω, ∫⁻ o, ENNReal.ofReal (s.meeting o ω) ∂Exchange.cuts (α : ℝ) N ∂P) =
      ∫⁻ ω, ENNReal.ofReal (α : ℝ) * (∫⁻ t, (∑' z : ℤ, ENNReal.ofReal (s.meeting (t, z) ω)) ∂μt) ∂P :=
    lintegral_congr_ae (Filter.Eventually.of_forall hinner)
  rw [step1, lintegral_const_mul _ hGmeas]
  congr 1
  have hswap : (∫⁻ ω, (∫⁻ t, (∑' z : ℤ, ENNReal.ofReal (s.meeting (t, z) ω)) ∂μt) ∂P) =
      ∫⁻ t, (∫⁻ ω, (∑' z : ℤ, ENNReal.ofReal (s.meeting (t, z) ω)) ∂P) ∂μt := by
    apply lintegral_lintegral_swap
    exact hTjoint.aemeasurable
  rw [hswap]
  have hinner_tsum (u : ℝ) : (∫⁻ ω, (∑' z : ℤ, ENNReal.ofReal (s.meeting (u, z) ω)) ∂P) =
      ∑' z : ℤ, (∫⁻ ω, ENNReal.ofReal (s.meeting (u, z) ω) ∂P) :=
    lintegral_tsum (fun z => (hsection u z).aemeasurable)
  have step4 : (∫⁻ u, (∫⁻ ω, (∑' z : ℤ, ENNReal.ofReal (s.meeting (u, z) ω)) ∂P) ∂μt) =
      ∫⁻ u, (∑' z : ℤ, (∫⁻ ω, ENNReal.ofReal (s.meeting (u, z) ω) ∂P)) ∂μt :=
    lintegral_congr_ae (Filter.Eventually.of_forall hinner_tsum)
  rw [step4, lintegral_tsum]
  intro z
  have hTz : Measurable (fun q : ℝ × Ω => ENNReal.ofReal (s.meeting (q.1, z) q.2)) := by
    have hm : Measurable (fun q : ℝ × Ω => ((q.1, z), q.2)) := by fun_prop
    exact hmeas.ennreal_ofReal.comp hm
  exact (Measurable.lintegral_prod_right hTz).aemeasurable

end TetrominoDeposition.Exchange.PriceIdentity
