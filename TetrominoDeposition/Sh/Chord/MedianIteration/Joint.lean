/-
Le Chen. P:sh-chord A4b. The joint experiment with a fresh splice. Book, Chapters 14 and 20.
Adapted from Cell/StripReplacementPair, StripReplacementRamp and StripTruncationPair.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Prefix
public import TetrominoDeposition.Sh.Chord.MedianIteration.Median.Translation
public import TetrominoDeposition.Cell.StripReplacementCost
public import TetrominoDeposition.Cell.CombineLaws

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (SlideList endsBy excessMoments rampTail ramp_pull recordScore clipRecord)

namespace Marked

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

open MarkReplace (early late late_meas attach_early refresh refresh_early refresh_late
  excerpt_eq excerpt late_zero)
open MarkReplace.Counting (refresh_overwrite)

variable {l : Time} {v : SlideList}

def pair (a l : Time) (v : SlideList) (p : Film × Film × Film) : Film × Film :=
  (refreshChild a l v p.1 p.2.1,p.2.2)

def changed (a l : Time) (v : SlideList) (A : Set ℤ) (e : Film × Film) : Film :=
  refreshChild a l v e.1 (spliceRows A (windFilm v (late a e.1),e.2))

lemma changed_pair (hv : endsBy v l) (a : Time) (A : Set ℤ) (p : Film × Film × Film) :
    changed a l v A (pair a l v p) = refreshChild a l v p.1 (spliceRows A p.2) := by
  obtain ⟨f,g,h⟩ := p
  let x := refreshChild a l v f g
  let y := spliceRows A (windFilm v (late a x),h)
  have he : early l y = early l (spliceRows A (g,h)) := by
    unfold y x
    erw [splice_prefix, splice_prefix, restart_prefix hv]
  change refreshChild a l v (refreshChild a l v f g) y = refreshChild a l v f _
  erw [refreshChild_eq, refreshChild_eq, refreshChild_eq, refresh_overwrite, refresh, ← attach_early l (windFilm _ y),
    wind_prefix (undo_ends hv) he, attach_early]
  rfl

lemma pair_mp (hc : Inputs μ ρ frames flags) (a l : Time) (v : SlideList) :
    MeasurePreserving (pair a l v) (ρ.prod (ρ.prod ρ)) (ρ.prod ρ) :=
  ((refreshChild_mp hc a l v).prod (MeasurePreserving.id ρ)).comp (left_assoc ρ ρ ρ)

lemma changed_mp (hc : Inputs μ ρ frames flags) (hv : endsBy v l)
    (a : Time) (A : Set ℤ) : MeasurePreserving (changed a l v A) (ρ.prod ρ) ρ := by
  have hx := refreshChild_mp hc a l v
  refine mp_of_first (pair_mp hc a l v) (hx.measurable.comp (measurable_fst.prodMk
    ((splice_mp hc A).measurable.comp ((((winds_mp hc v).measurable.comp
      (late_meas a)).comp measurable_fst).prodMk measurable_snd)))) ?_
  rw [show changed a l v A ∘ pair a l v =
      fun p => refreshChild a l v p.1 (spliceRows A p.2) from funext (changed_pair hv a A)]
  exact hx.comp ((MeasurePreserving.id ρ).prod (splice_mp hc A))

lemma clips (T a l : Time) (v : SlideList) (A : Set ℤ) (e : Film × Film) :
    clipRecord 0 a (tape e.1) = clipRecord 0 a (tape (changed a l v A e)) ∧
    clipRecord (a+l) (T-(a+l)) (tape e.1) =
      clipRecord (a+l) (T-(a+l)) (tape (changed a l v A e)) := by
  have eqs (f g : MarkReplace.Film) :
      clipRecord 0 a (MarkReplace.tape f) =
        clipRecord 0 a (MarkReplace.tape (refresh a l f g)) ∧
      clipRecord (a+l) (T-(a+l)) (MarkReplace.tape f) =
        clipRecord (a+l) (T-(a+l)) (MarkReplace.tape (refresh a l f g)) := by
    simp only [← excerpt_eq, excerpt, late_zero, refresh_early, refresh_late, and_self]
  rw [changed, refreshChild_eq]
  exact eqs e.1 (windFilm (Chord.undoSlides v) (spliceRows A (windFilm v (late a e.1), e.2)))

def change (X : Film → Film → Film) (S : Set ℤ) (G : Film → ℝ)
    (p : Film × Film × Film) := G (X p.1 p.2.1) - G (X p.1 (spliceRows S p.2))

lemma change_two {X : Film → Film → Film} {S : Set ℤ} {G : Film → ℝ} (hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ)
    (hs : MeasurePreserving (spliceRows S) (ρ.prod ρ) ρ) (hg : MemLp G 2 ρ) :
    MemLp (change X S G) 2 (ρ.prod (ρ.prod ρ)) := by
  have hp : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hi := hg.comp_measurePreserving hx
  exact (hi.comp_measurePreserving ((MeasurePreserving.id ρ).prod hp)).sub
    (hi.comp_measurePreserving ((MeasurePreserving.id ρ).prod hs))

lemma law (hc : Inputs μ ρ frames flags) (hv : endsBy v l)
    (T a : Time) (A : Set ℤ) (u : ℝ) (b : Bool) (m z q : ℝ) :
    let G := rampReader T u b m z q
    let H := rampTail b m z q ∘ recordScore T u ∘ tape
    let J := changed a l v A
    let Y := change (refreshChild a l v) A G
    Measurable Y ∧ MemLp Y 2 (ρ.prod (ρ.prod ρ)) ∧
      IdentDistrib Y (H ∘ Prod.fst - H ∘ J) (ρ.prod (ρ.prod ρ)) (ρ.prod ρ) := by
  intro G H J Y
  have hg : Measurable G :=
    rampReader_meas T u b m z q
  have := law_instance ρ
  have eg : G =ᵐ[ρ] H := by
    filter_upwards [MarkReplace.film_ready hc] with f hf
    change G f = rampTail b m z q (recordScore T u (tape f))
    exact rampReader_eq T u b m z q _ hf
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
    change_two (refreshChild_mp hc a l v) (splice_mp hc A)
      (rampReader_two hc T u b m z q),?_⟩
  rw [he]
  refine (ramp_pull (pair_mp hc a l v) hd.aemeasurable).trans (.of_ae_eq hd.aemeasurable ?_)
  filter_upwards [hp.quasiMeasurePreserving.ae eg,hj.quasiMeasurePreserving.ae eg]
    with p hf hg'
  exact congrArg₂ (· - ·) hf hg'

/-- A two-film test prices the same random difference as in the experiment
with a common exterior and a fresh pair of child films. -/
lemma changed_excess (hc : Inputs μ ρ frames flags) [IsProbabilityMeasure μ]
    {T a : Time} {u m z q M R π C S : ℝ} {b : Bool}
    (hv : endsBy v l) (h : childChanges ρ μ T a l u b m z q M R π C S)
    (A : Set ℤ) :
    let Δ := change (refreshChild a l v) A (rampReader T u b m z q)
    let Q := ρ.prod (ρ.prod ρ)
    Measurable Δ ∧ MemLp Δ 2 Q ∧ excessMoments Q Δ M R π C S := by
  obtain ⟨hm,h₂,hL⟩ := law hc hv T a A u b m z q
  refine ⟨hm,h₂,StripReplacement.same_excess hL ?_⟩
  let J := changed a l v A
  have hj := Median.pullInputs hc (changed_mp hc hv a A)
  exact (h (frames ∘ J) (flags ∘ J) hj (.of_forall (clips T a l v A))).2.1

end Marked

end TetrominoDeposition.Sh.Link
