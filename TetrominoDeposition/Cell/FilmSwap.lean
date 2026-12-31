/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmSlide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

/-- Exchange an initial interval of the two independent films. -/
def swapInitial (s : Time) (p : Film × Film) :=
  (attachFilm s p.2 (late s p.1),attachFilm s p.1 (late s p.2))

lemma swap_initial_mp (hc : MarkedClocks α ρ frames flags) (s : Time) :
    MeasurePreserving (swapInitial s) (ρ.prod ρ) (ρ.prod ρ) := by
  let A := pastLaw ρ s
  have hb := pair_by_side A ρ A ρ
  have he := (pair_by_side A A ρ ρ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id (ρ.prod ρ))).comp hb)
  have h := ((stitch_mp hc s).prod (stitch_mp hc s)).comp
    (he.comp ((split_film hc s).prod (split_film hc s)))
  convert h using 1
  funext p
  exact Prod.ext (attach_early s p.2 _).symm (attach_early s p.1 _).symm

def refresh (t s : Time) (f g : Film) :=
  attachFilm t f (attachFilm s g (late (t+s) f))

def swapFilm (t s : Time) (p : Film × Film) :=
  (refresh t s p.1 p.2,attachFilm s (late t p.1) (late s p.2))

lemma swap_film_mp (hc : MarkedClocks α ρ frames flags) (t s : Time) :
    MeasurePreserving (swapFilm t s) (ρ.prod ρ) (ρ.prod ρ) := by
  let A := pastLaw ρ t
  have h₁ := (measurePreserving_prodAssoc A ρ ρ).comp
    ((split_film hc t).prod (MeasurePreserving.id ρ))
  have h₂ := ((stitch_mp hc t).prod (MeasurePreserving.id ρ)).comp (left_assoc A ρ ρ)
  have h := h₂.comp (((MeasurePreserving.id A).prod (swap_initial_mp hc s)).comp h₁)
  convert h using 1
  funext p
  refine Prod.ext ?_ rfl
  change refresh t s p.1 p.2 = attachFilm t (early t p.1)
    (attachFilm s p.2 (late s (late t p.1)))
  rw [attach_early,late_add]
  rfl

end Chord

end TetrominoDeposition.Cell
