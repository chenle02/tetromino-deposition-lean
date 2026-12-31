/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.TranslatedFamilies

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {J : Ω → Film} {Φ : Catalogue → ℝ} {X : FilmL ρ}
  {K : Catalogue → Catalogue → Catalogue} {L' : Film × Film → Film}
  (hc : MarkedClocks α ρ frames flags)

def changedScore (D : Ω → Catalogue) (T t s : Time) (w : ℝ) (p : Ω × Ω) :=
  recordScore T w (renewPiece t s (D p.1) (D p.2))

include hc in
lemma changed_law (hj : MeasurePreserving J P ρ) (he : ∀ᵐ ω ∂P, tape (J ω) = D ω)
    (T t s : Time) (w : ℝ) :
    IdentDistrib (changedScore D T t s w) (recordScore T w ∘ D) (P.prod P) P := by
  have hm := (refresh_mp hc t s).comp (hj.prod hj)
  have hh := ramp_pull hm (film_score_ae hc T w)
  refine IdentDistrib.trans ?_ (equal_projection hc hj he T w).symm
  refine (IdentDistrib.of_ae_eq hh.aemeasurable_fst ?_).symm.trans hh
  have hf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have hg : MeasurePreserving Prod.snd (P.prod P) P := measurePreserving_snd
  filter_upwards [hf.quasiMeasurePreserving.ae he,hg.quasiMeasurePreserving.ae he] with p hp hq
  exact congrArg (recordScore T w) (congrArg₂ (renewPiece t s) hp hq)

end Chord

end TetrominoDeposition.Cell
