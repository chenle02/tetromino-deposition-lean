/-
Le Chen. P:sh-chord A4a. Projection for marked anchor records. Book, Chapters 14 and 20.
Adapted from Cell/PieceProjection, PieceLinearity, PiecePair.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.Partition

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (average_two section_congr ramp_pull)

namespace MarkReplace.Counting

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {μ : Measure Mark}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

section PieceProjection

abbrev FilmL (ρ : Measure Film) := Lp ℝ 2 ρ

def pieceAvg (ρ : Measure Film) (t s : Time) (F : Film → ℝ) (f : Film) :=
  ∫ g, F (refresh t s f g) ∂ρ

def alternate (t s : Time) (p : Film × Film) := refresh t s p.1 p.2

variable (hc : Inputs μ ρ frames labels)

include hc in
lemma alternate_mem (t s : Time) (hF : MemLp F 2 ρ) :
    MemLp (F ∘ alternate t s) 2 (ρ.prod ρ) :=
  hF.comp_measurePreserving (refresh_mp hc t s)

include hc in
lemma pieceAvg_mem (t s : Time) (hF : MemLp F 2 ρ) :
    MemLp (pieceAvg ρ t s F) 2 ρ := average_two (alternate_mem hc t s hF)

include hc in
lemma pieceAvg_congr (t s : Time) (he : F =ᵐ[ρ] G) :
    pieceAvg ρ t s F =ᵐ[ρ] pieceAvg ρ t s G :=
  section_congr (Z:=F ∘ alternate t s) (Z':=G ∘ alternate t s)
    ((refresh_mp hc t s).quasiMeasurePreserving.ae he)

def projectPiece (hc : Inputs μ ρ frames labels) (t s : Time) (X : FilmL ρ) :
    FilmL ρ := (pieceAvg_mem hc t s (Lp.memLp X)).toLp _

lemma proj_ae (t s : Time) (X : FilmL ρ) :
    ⇑(projectPiece hc t s X) =ᵐ[ρ] pieceAvg ρ t s X := MemLp.coeFn_toLp _

lemma proj_origin (t : Time) (X : FilmL ρ) : projectPiece hc t 0 X = X := by
  apply Lp.ext
  refine (proj_ae hc t 0 X).trans ?_
  exact Eventually.of_forall fun f => by simp [pieceAvg,refresh_zero]

end PieceProjection

section PieceLinearity

variable (hc : Inputs μ ρ frames labels)

lemma proj_sub (t s : Time) (X Y : FilmL ρ) :
    projectPiece hc t s (X-Y) = projectPiece hc t s X-projectPiece hc t s Y := by
  apply Lp.ext
  refine (proj_ae hc t s _).trans ((pieceAvg_congr hc t s (Lp.coeFn_sub X Y)).trans ?_)
  refine EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm
  have hx := (alternate_mem hc t s (Lp.memLp X)).integrable one_le_two
  have hy := (alternate_mem hc t s (Lp.memLp Y)).integrable one_le_two
  filter_upwards [hx.prod_right_ae,hy.prod_right_ae,proj_ae hc t s X,proj_ae hc t s Y]
    with f hf hg h₁ h₂
  rw [Pi.sub_apply,h₁,h₂]
  exact integral_sub hf hg

lemma proj_idem (t s : Time) (X : FilmL ρ) :
    projectPiece hc t s (projectPiece hc t s X) = projectPiece hc t s X := by
  apply Lp.ext
  refine (proj_ae hc t s _).trans ((pieceAvg_congr hc t s (proj_ae hc t s X)).trans ?_)
  refine EventuallyEq.trans ?_ (proj_ae hc t s X).symm
  exact Eventually.of_forall fun f => by simp [pieceAvg,refresh_overwrite]

end PieceLinearity

section PiecePair

variable (hc : Inputs μ ρ frames labels)

omit [IsProbabilityMeasure ρ] in
lemma film_inner (X Y : FilmL ρ) :
    inner ℝ X Y = ∫ f, X f*Y f ∂ρ := by
  simp only [L2.inner_def,Real.inner_apply]

omit [IsProbabilityMeasure ρ] in
lemma film_square (X : FilmL ρ) :
    ‖X‖^2 = ∫ f, (X f)^2 ∂ρ := by
  rw [← real_inner_self_eq_norm_sq,film_inner]
  simp only [pow_two]

include hc in
lemma alternate_pair (t s : Time) (X Y : FilmL ρ) :
    Integrable (fun p : Film × Film => X p.1*Y (alternate t s p)) (ρ.prod ρ) := by
  have he : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  exact ((Lp.memLp X).comp_measurePreserving he).integrable_mul
    (alternate_mem hc t s (Lp.memLp Y))

lemma proj_pair (t s : Time) (X Y : FilmL ρ) :
    inner ℝ X (projectPiece hc t s Y) =
      ∫ p : Film × Film, X p.1*Y (alternate t s p) ∂ρ.prod ρ := by
  rw [film_inner,integral_prod _ (alternate_pair hc t s X Y)]
  apply integral_congr_ae
  filter_upwards [proj_ae hc t s Y] with f hf
  rw [hf,integral_const_mul]
  rfl

lemma proj_symmetric (t s : Time) (X Y : FilmL ρ) :
    inner ℝ (projectPiece hc t s X) Y = inner ℝ X (projectPiece hc t s Y) := by
  rw [real_inner_comm,proj_pair,proj_pair]
  have hu := ramp_pull (swap_film_mp hc t s) (alternate_pair hc t s X Y).aemeasurable
  refine Eq.trans ?_ hu.integral_eq
  exact integral_congr_ae (Eventually.of_forall fun p => by
    simp only [Function.comp_apply,alternate,swapFilm,refresh_inverse,mul_comm])

end PiecePair

end MarkReplace.Counting

end TetrominoDeposition.Sh.Link
