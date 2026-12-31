/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofReader
public import TetrominoDeposition.Ordered.Rearrange

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

universe u

namespace Restore

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {d : Cuts.Data} {L : ℝ}

variable {M : Space}

/-- Change the realization, keeping the full (possibly zero) cut volume. -/
lemma transfer (hM : M.Law) (hn : Clocks P N) {f : Counts → Cut → ℝ} (hf : Reads d f)
    (hi : Integrable (fun x : Cut × Ω => f (N x.2) x.1) ((cuts 1 d.T).prod P))
    (U : Set Cut) :
    let ν := (cuts 1 d.T).restrict U
    Integrable (fun x => f (counts x.2) x.1) (ν.prod M.μ) ∧
    (∫ x, f (counts x.2) x.1 ∂ν.prod M.μ) =
      ∫ o, ∫ ω, f (N ω) o ∂P ∂ν := by
  intro ν
  have := hM.1
  have hc := hM.2.1
  have hid : ProbabilityTheory.IdentDistrib counts N M.μ P :=
    Cell.independent_family hc.2.2.1 hn.2.2.1 (fun _ => hc.1.eval) (fun _ => hn.1.eval)
      fun i => Cell.site_law hc hn i i
  have hp : ProbabilityTheory.IdentDistrib (Prod.map (id : Cut → Cut) counts)
      (Prod.map (id : Cut → Cut) N) (ν.prod M.μ) (ν.prod P) := by
    refine ⟨(measurable_id.prodMap hc.1).aemeasurable,
      (measurable_id.prodMap hn.1).aemeasurable,?_⟩
    rw [← Measure.map_prod_map ν M.μ measurable_id hc.1,
      ← Measure.map_prod_map ν P measurable_id hn.1,hid.map_eq]
  obtain ⟨g,hg,he⟩ := reader hf
  have hg' := hp.comp hg
  have h₁ := (eval_ae hc he).filter_mono (ae_mono (Measure.prod_mono
    (show ν ≤ cuts 1 d.T from Measure.restrict_le_self) le_rfl))
  have h₂ := (eval_ae hn he).filter_mono (ae_mono (Measure.prod_mono
    (show ν ≤ cuts 1 d.T from Measure.restrict_le_self) le_rfl))
  have h := (ProbabilityTheory.IdentDistrib.of_ae_eq hg'.aemeasurable_fst h₁).symm.trans
    (hg'.trans (ProbabilityTheory.IdentDistrib.of_ae_eq hg'.aemeasurable_snd h₂))
  have hi' := hi.mono_measure (Measure.prod_mono
    (show ν ≤ cuts 1 d.T from Measure.restrict_le_self) le_rfl)
  exact ⟨h.integrable_iff.mpr hi',h.integral_eq.trans (integral_prod _ hi')⟩

lemma finite (t : Trial) : IsFiniteMeasure t.volume := by
  constructor
  rw [Trial.volume,Measure.restrict_apply_univ]
  have h := cuts_sites (α := 1) (N := t.T) (r := (t.n:ℝ) ^ (4:ℝ)) (by positivity)
  exact ((measure_mono (fun o (ho : o ∈ t.region) => ho.2.2)).trans h).trans_lt (by finiteness)

-- Ordered/Rearrange.pair_law and separate with finite cut volume.
variable {τ : Measure Cut} {Q : Measure Clock} [IsFiniteMeasure τ] [IsProbabilityMeasure Q]

lemma pair (τ : Measure Cut) (Q : Measure Clock) [IsFiniteMeasure τ] [IsProbabilityMeasure Q] :
    MeasurePreserving Ordered.rearrange (Ordered.jointLaw τ Q) ((τ.prod Q).prod (τ.prod Q)) := by
  have h1 := measurePreserving_prodAssoc τ τ (Q.prod Q)
  have h2 := MeasurePreserving.symm _ (measurePreserving_prodAssoc τ Q Q)
  have hs : MeasurePreserving Prod.swap (τ.prod Q) (Q.prod τ) := Measure.measurePreserving_swap
  have h3 := hs.prod (MeasurePreserving.id Q)
  have h4 := measurePreserving_prodAssoc Q τ Q
  have h5 := MeasurePreserving.symm _ (measurePreserving_prodAssoc τ Q (τ.prod Q))
  exact h5.comp (((MeasurePreserving.id τ).prod (h4.comp (h3.comp h2))).comp h1)

lemma product {f g : Cut × Clock → ℝ} (hf : Integrable f (τ.prod Q)) (hg : Integrable g (τ.prod Q)) :
    Integrable (fun z => f (Ordered.rearrange z).2 * g (Ordered.rearrange z).1)
      (Ordered.jointLaw τ Q) ∧
    (∫ z, f (Ordered.rearrange z).2 * g (Ordered.rearrange z).1 ∂Ordered.jointLaw τ Q) =
      (∫ x, f x ∂τ.prod Q) * ∫ x, g x ∂τ.prod Q := by
  have hp := (Measure.measurePreserving_swap (μ := τ.prod Q) (ν := τ.prod Q)).comp (pair τ Q)
  have hi := hf.mul_prod hg
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  have hm := hi.aestronglyMeasurable
  rw [← hp.map_eq] at hm
  exact (integral_map hp.aemeasurable hm).symm.trans (by rw [hp.map_eq,integral_prod_mul])

end Restore

end TetrominoDeposition.Sh.Swap
