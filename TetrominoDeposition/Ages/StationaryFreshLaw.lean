/-
Le Chen. Replacing the suffix record by the record of an independent sample. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StationaryFreshLocal
public import TetrominoDeposition.Ages.PinnedInputRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {t s : ℝ}

lemma fresh_record_pair (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    IdentDistrib (fun z : Ω × Ω => (X.past s z.1,X.piece 0 t z.2))
      (fun ω => (X.past s ω,X.piece s t ω)) (X.law.prod X.law) X.law := by
  obtain ⟨hp,hf,hi⟩ := X.clock_cut h s
  have hm := ((h.2.2.2.2.2 X.α Ω X.law X.N X.B X.clocks).2.2 (fun _ => X.physical t)).1
  have h₀ : Measurable (X.piece 0 t) := hm.comp (X.clock_cut h 0).2.1
  have h₁ : Measurable (X.piece s t) := hm.comp hf
  have hi' : IndepFun (X.past s) (X.piece s t) X.law := hi.comp measurable_id hm
  have hl (a : ℝ) (ha : 0 ≤ a) : IdentDistrib (X.piece a t) (X.record t) X.law X.law := by
    simpa only [add_zero,Prod.mk.eta] using! hk.2.1 a ha t ht 0
  refine ⟨(hp.prodMap h₀).aemeasurable,(hp.prodMk h₁).aemeasurable,?_⟩
  refine (Measure.map_prod_map X.law X.law hp h₀).symm.trans ?_
  rw [hi'.map_prod_eq_prod_map_map hp.aemeasurable h₁.aemeasurable,
    (hl 0 le_rfl).map_eq,(hl s hs).map_eq]

/-- The input profile and relative record have the same joint law on
the two samples and on the two sides of a deterministic cut. -/
lemma fresh_profile_pair (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    IdentDistrib (fun z : Ω × Ω => (repin (fun i => X.score 0 s 0 i z.1),X.piece 0 t z.2))
      (fun ω => (repin (fun i => X.score 0 s 0 i ω),X.piece s t ω))
      (X.law.prod X.law) X.law := by
  choose f hf he using pin_reader h hk hs 0
  let P : ClockField → Profile ℝ := fun b i => f i b
  have hp : Measurable P := Measurable.of_eval hf
  have he' : ∀ᵐ ω ∂X.law, P (X.past s ω) = repin (fun i => X.score 0 s 0 i ω) := by
    filter_upwards [ae_all_iff.mpr he] with ω hω
    exact funext fun i => (hω i).symm
  have hl := (fresh_record_pair h hk ht hs).comp (hp.prodMap measurable_id)
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq hl.aemeasurable_fst ?_).symm
    (hl.trans (IdentDistrib.of_ae_eq hl.aemeasurable_snd ?_))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae he'] with z hz
    exact Prod.ext hz rfl
  filter_upwards [he'] with ω hω
  exact Prod.ext hω rfl

end TetrominoDeposition.Ages.Diagram
