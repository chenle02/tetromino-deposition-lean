/-
Le Chen. The same variance rate under random counts and the total variance formula. Book,
Chapter 7.
-/
module

public import TetrominoDeposition.Ring.CountContribution
public import TetrominoDeposition.Ring.PoissonMix

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Z : Ω → Stream L} {N : Time → Ω → ℕ} {γ σ₂ C : ℝ}

lemma conditional_variance_rate (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (hc : CountRate P Z γ σ₂ C)
    (hn : ∀ t, Measurable (N t) ∧ IndepFun (N t) Z P ∧ HasLaw (N t) (poissonMeasure (L*t)) P) :
    Tendsto (fun t : Time => (∫ ω, condVar (MeasurableSpace.comap (N t) inferInstance)
      (clockColumn Z (N t)) P ω ∂P) / (t:ℝ)) atTop (𝓝 ((L:ℝ)*σ₂)) := by
  have ht := poisson_mix_limit (L := L) (v := fun n => variance (originColumn Z n) P)
    (fun t => (hn t).1) (fun t => (hn t).2.2) hc.2
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  congr 1
  exact integral_congr_ae (clockColumn_condVar ha h (hn t).1 (hn t).2.1
    (clockColumn_l2 ha h (hn t).1 (hn t).2.1 (hn t).2.2)).symm

lemma clock_rates (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (hc : CountRate P Z γ σ₂ C)
    (hn : ∀ t, Measurable (N t) ∧ IndepFun (N t) Z P ∧ HasLaw (N t) (poissonMeasure (L*t)) P) :
    ClockRates P Z N γ σ₂ := by
  have hf (t : Time) := clockColumn_l2 ha h (hn t).1 (hn t).2.1 (hn t).2.2
  have hv := conditional_variance_rate ha h hc hn
  have he := conditional_mean_rate ha h hc hn
  refine ⟨hf,hv,he,?_⟩
  rw [mul_add]
  refine (hv.add he).congr' (Eventually.of_forall fun t => ?_)
  rw [← add_div,integral_condVar_add_variance_condExp (hn t).1.comap_le (hf t)]
  rfl

theorem heightRates.{u} : HeightRates.{u} := by
  intro L _ μ _ ha hp
  obtain ⟨h₁,h₂,h₃,σ₂,C,hσ,hC,hc⟩ := countHeightRate.{u} L μ ha hp
  refine ⟨h₁,h₂,h₃,σ₂,C,hσ,hC,?_⟩
  intro S _ P _ Z h
  have hv := hc S P Z h
  exact ⟨hv,fun _ hn => clock_rates ha h hv hn⟩

theorem ringHeightRates.{u} : RingHeightRates.{u} := by
  intro L _ μ _ ha hp
  obtain ⟨_,_,_,σ₂,C,hσ,hC,hr⟩ := heightRates.{u} L μ ha hp
  refine ⟨σ₂,C,hσ,hC,?_⟩
  intro S _ P _ N B A hi hA R K Z H γ
  have he : γ = launchSpeed L μ := by
    have hv : ringSpeed P H = (L:ℝ) * launchSpeed L μ :=
      ((fixedSpeeds.{u} L μ ha S P).2 N B A hi hA).1
    unfold γ
    rw [hv,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne L))]
  obtain ⟨_,_,mk,_,_,hz,hd,ht⟩ := hA
  rw [he]
  have hh := hr S P Z hz
  exact ⟨rfl,hh.1,hh.2 K fun t =>
    ⟨mk.eval,hd.comp (measurable_pi_apply t) measurable_id,(ht t).1⟩⟩

end TetrominoDeposition.Ring
