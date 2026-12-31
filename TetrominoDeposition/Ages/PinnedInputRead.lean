/-
Le Chen. Read the pinned score from the clocks before a deterministic cut. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PinnedInputDef
public import TetrominoDeposition.Ages.CutCopiesWinner
import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ages.Diagram

open Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

/-- Read an attaining site and its integer weight together, so that the
score is a measurable function of the record up to a null set. -/
lemma Sees.score_reader {Y : Ω → ClockField} {a p : ℝ}
    (hs : X.Sees Y a p) (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u : ℝ) (y : ℤ) :
    ∃ g : ClockField → ℝ, Measurable g ∧ X.score a p u y =ᵐ[X.law] g ∘ Y := by
  let v (i : ℤ × ℤ) := X.d*i.2 - X.drift*p + u*((i.1:ℝ)-y)
  let A (i : ℤ × ℤ) := {ω | X.slabWeight a p i.1 y ω = ↑i.2 ∧ X.score a p u y ω ≤ v i}
  have hm (i : ℤ × ℤ) : X.Reads Y (A i) :=
    (hs.weight hk ha hp i.1 y i.2).inter (hs.score_le hk ha hp u y (v i))
  obtain ⟨f,hf,he⟩ := reads_choose hm
  refine ⟨v ∘ f,(measurable_of_countable v).comp hf,?_⟩
  filter_upwards [hk.1,he] with ω hω hw
  obtain ⟨x,k,hk',hq⟩ := score_winner hω.1 hω.2 a p u y
  have hh := hw ⟨(x,k),hk',hq.le⟩
  have hw' : X.HasScore a p u (f (Y ω)).1 y ω (v (f (Y ω))) :=
    ⟨(f (Y ω)).2,hh.1,rfl⟩
  exact le_antisymm hh.2 (hw'.le_score hω.1 hω.2)

lemma pin_reader (h : LineInput.{v}) (hk : X.KernelInput) {z : ℝ} (hz : 0 ≤ z)
    (u : ℝ) (x : ℤ) :
    ∃ f : ClockField → ℝ, Measurable f ∧ X.pinScore u z x =ᵐ[X.law] f ∘ X.past z := by
  have hs := X.past_sees h le_rfl hz (zero_add z).le
  obtain ⟨f,hf,he⟩ := hs.score_reader hk le_rfl hz u x
  obtain ⟨g,hg,he'⟩ := hs.score_reader hk le_rfl hz u 0
  refine ⟨fun i => f i - g i,hf.sub hg,?_⟩
  filter_upwards [he,he'] with ω hw hw'
  exact congrArg₂ (· - ·) hw hw'

lemma past_setIntegral (h : LineInput.{v}) {z : ℝ} {F : Ω → ℝ} {E : Set Ω}
    (he : X.Reads (X.future z) E)
    (hr : ∃ f : ClockField → ℝ, Measurable f ∧ F =ᵐ[X.law] f ∘ X.past z) :
    (∫ ω in E, F ω ∂X.law) = X.law.real E * ∫ ω, F ω ∂X.law := by
  obtain ⟨U,hU,hE⟩ := he
  obtain ⟨f,hf,hF⟩ := hr
  obtain ⟨hp,hg,hi⟩ := X.clock_cut h z
  have hi' : Indep (MeasurableSpace.comap (X.future z) inferInstance)
      (MeasurableSpace.comap (X.past z) inferInstance) X.law := hi.symm
  have hm : MeasurableSet[MeasurableSpace.comap (X.future z) inferInstance]
      (X.future z ⁻¹' U) := ⟨U,hU,rfl⟩
  rw [setIntegral_congr_set hE, measureReal_congr hE, integral_congr_ae hF]
  refine (integral_congr_ae (ae_restrict_of_ae hF)).trans ?_
  exact hi'.setIntegral_eq_mul hg.comap_le hp.aemeasurable hm hf.aestronglyMeasurable

end TetrominoDeposition.Ages.Diagram
