/-
Le Chen. The law of the actual ramp change under a row splice. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReplacementPair
public import TetrominoDeposition.Cell.StripReplacementExcess
public import TetrominoDeposition.Cell.StripRampMoment
public import TetrominoDeposition.Cell.StripTruncationPair
public import TetrominoDeposition.Cell.PriorityExtend

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripReplacement

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {l : Time} {v : SlideList}

lemma clips (T a l : Time) (v : SlideList) (A : Set ℤ) (e : Film × Film) :
    clipRecord 0 a (tape e.1) = clipRecord 0 a (tape (changed a l v A e)) ∧
    clipRecord (a+l) (T-(a+l)) (tape e.1) =
      clipRecord (a+l) (T-(a+l)) (tape (changed a l v A e)) := by
  simp only [← excerpt_eq, excerpt, late_zero, changed, refreshChild, refresh_early,
    refresh_late, and_self]

def reader (T : Time) (u : ℝ) (b : Bool) (m z q : ℝ) (f : Film) :=
  rampReader T u b m z q (frames f,flags f)

lemma law (hc : MarkedClocks α ρ frames flags) (hv : endsBy v l)
    (T a : Time) (A : Set ℤ) (u : ℝ) (b : Bool) (m z q : ℝ) :
    let G := reader T u b m z q
    let H := rampTail b m z q ∘ recordScore T u ∘ tape
    let J := changed a l v A
    let Y := StripTruncation.change (refreshChild a l v) A G
    Measurable Y ∧ MemLp Y 2 (ρ.prod (ρ.prod ρ)) ∧
      IdentDistrib Y (H ∘ Prod.fst - H ∘ J) (ρ.prod (ρ.prod ρ)) (ρ.prod ρ) := by
  intro G H J Y
  have hg : Measurable G :=
    (rampReader_meas T u b m z q).comp (frames_meas.prodMk flags_meas)
  have eg : G =ᵐ[ρ] H := by
    filter_upwards [film_ready hc] with f hf
    change G f = rampTail b m z q (recordScore T u (tape f))
    rw [tape_eq]
    exact rampReader_eq T u b m z q _ hf.1 hf.2
  have hp : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hj : MeasurePreserving J (ρ.prod ρ) ρ := changed_mp hc hv a A
  have hd : Measurable (G ∘ Prod.fst - G ∘ J) :=
    (hg.comp hp.measurable).sub (hg.comp hj.measurable)
  have he : Y = (G ∘ Prod.fst - G ∘ J) ∘ pair a l v := by
    funext p
    change Y p = G (pair a l v p).1 - G (changed a l v A (pair a l v p))
    rw [changed_pair hv]
    rfl
  refine ⟨by rw [he]; exact hd.comp (pair_mp hc a l v).measurable,
    StripTruncation.change_two (refreshChild_mp hc a l v) (splice_mp hc A)
      (rampReader_two hc T u b m z q),?_⟩
  rw [he]
  refine (ramp_pull (pair_mp hc a l v) hd.aemeasurable).trans (.of_ae_eq hd.aemeasurable ?_)
  filter_upwards [hp.quasiMeasurePreserving.ae eg,hj.quasiMeasurePreserving.ae eg]
    with p hf hg'
  exact congrArg₂ (· - ·) hf hg'

end StripReplacement

end TetrominoDeposition.Cell
