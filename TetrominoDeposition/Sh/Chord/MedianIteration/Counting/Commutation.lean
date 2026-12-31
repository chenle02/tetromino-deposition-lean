/-
Le Chen. P:sh-chord A4a. Commutation for marked anchor records. Book, Chapters 14 and 20.
Adapted from Cell/RefreshTwice, CombineSections, KeepWindow.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.Projection

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (ramp_pull)

namespace MarkReplace.Counting

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {μ : Measure Mark}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable (hc : Inputs μ ρ frames labels)

section RefreshTwice

def twoReplacements (t s u d : Time) (p : Film × Film × Film) :=
  refresh u d (refresh t s p.1 p.2.1) p.2.2

include hc in
lemma twice_mp (t s u d : Time) :
    MeasurePreserving (twoReplacements t s u d) (ρ.prod (ρ.prod ρ)) ρ := by
  have h := ((refresh_mp hc u d).comp ((refresh_mp hc t s).prod (MeasurePreserving.id ρ))).comp
    (left_assoc ρ ρ ρ)
  exact h

lemma nested_ae (t s u d : Time) (X : FilmL ρ) :
    ⇑(projectPiece hc t s (projectPiece hc u d X)) =ᵐ[ρ]
      (fun f => ∫ g, ∫ v, X (refresh u d (refresh t s f g) v) ∂ρ ∂ρ) :=
  (proj_ae hc t s _).trans (pieceAvg_congr hc t s (proj_ae hc u d X))

include hc in
lemma nested_sections (t s u d : Time) (X : FilmL ρ) :
    ∀ᵐ f ∂ρ, Integrable (fun p : Film × Film =>
      X (refresh u d (refresh t s f p.1) p.2)) (ρ.prod ρ) :=
  (((Lp.memLp X).comp_measurePreserving (twice_mp hc t s u d)).integrable
    one_le_two).prod_right_ae

lemma proj_comm (ht : t+s ≤ u) (d : Time) (X : FilmL ρ) :
    projectPiece hc t s (projectPiece hc u d X) =
      projectPiece hc u d (projectPiece hc t s X) := by
  apply Lp.ext
  refine (nested_ae hc t s u d X).trans (EventuallyEq.trans ?_
    (nested_ae hc u d t s X).symm)
  filter_upwards [nested_sections hc t s u d X] with f hf
  rw [integral_integral_swap (f:=fun g v => X (refresh u d (refresh t s f g) v)) hf]
  simp only [refresh_commute ht]

end RefreshTwice

section CombineSections

lemma nested_collapse {J : Film × Film → Film}
    (hj : MeasurePreserving J (ρ.prod ρ) ρ) (X : FilmL ρ)
    (h : ∀ f g v, refresh u d (refresh t s f g) v = J (f,attachFilm l g v)) :
    ⇑(projectPiece hc t s (projectPiece hc u d X)) =ᵐ[ρ]
      (fun f => ∫ g, X (J (f,g)) ∂ρ) := by
  refine (nested_ae hc t s u d X).trans ?_
  have hi := ((Lp.memLp X).comp_measurePreserving hj).integrable one_le_two
  filter_upwards [nested_sections hc t s u d X,hi.prod_right_ae] with f hf hg
  have he := ramp_pull (attach_mp hc l) (F:=fun g => X (J (f,g))) hg.aemeasurable
  refine Eq.trans ?_ he.integral_eq
  refine (integral_prod _ hf).symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun p => congrArg (fun q => X q) (h f p.1 p.2))

lemma proj_adjacent (t s d : Time) (X : FilmL ρ) :
    projectPiece hc t s (projectPiece hc (t+s) d X) = projectPiece hc t (s+d) X := by
  apply Lp.ext
  exact (nested_collapse hc (refresh_mp hc t (s+d)) X (l:=s)
    (fun f g v => refresh_follow t s d f g v)).trans (proj_ae hc t (s+d) X).symm

end CombineSections

section KeepWindow

def preserveChild (t s h l : Time) (p : Film × Film) :=
  refresh t s p.1 (refresh h l p.2 (late (t+h) p.1))

include hc in
lemma preserveChild_mp (t h l d : Time) :
    MeasurePreserving (preserveChild t (h+l+d) h l) (ρ.prod ρ) ρ := by
  refine mp_of_first ((MeasurePreserving.id ρ).prod (attach_mp hc (h+l))) ?_ ?_
  · exact (refresh_mp hc t (h+l+d)).measurable.comp
      (measurable_fst.prodMk ((refresh_mp hc h l).measurable.comp
        (measurable_snd.prodMk ((late_meas (t+h)).comp measurable_fst))))
  convert twice_mp hc t h (t+h+l) d using 1
  funext p
  exact refresh_keep t h l d p.1 p.2.1 p.2.2

lemma keep_ae (t h l d : Time) (X : FilmL ρ) :
    ⇑(projectPiece hc t h (projectPiece hc (t+h+l) d X)) =ᵐ[ρ]
      (fun f => ∫ g, X (preserveChild t (h+l+d) h l (f,g)) ∂ρ) :=
  nested_collapse hc (preserveChild_mp hc t h l d) X
    (l:=h+l) (fun f g v => (refresh_keep t h l d f g v).symm)

end KeepWindow

end MarkReplace.Counting

end TetrominoDeposition.Sh.Link
