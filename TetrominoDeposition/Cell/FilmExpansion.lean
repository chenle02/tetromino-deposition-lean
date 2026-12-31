/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmRefresh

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

/-- Keep a translated prefix, insert a fresh film for duration d,
then use a transformation of the remaining film and independent data. -/
def openGap (t d : Time) (k : ℤ) (m : Film × Ω → Film) (p : Film × Film × Ω) :=
  attachFilm t (roll k p.1) (attachFilm d p.2.1 (m (late t p.1,p.2.2)))

lemma gap_mp (hc : MarkedClocks α ρ frames flags) (t d : Time) (k : ℤ)
    {m : Film × Ω → Film} (hm : MeasurePreserving m (ρ.prod P) ρ) :
    MeasurePreserving (openGap t d k m) (ρ.prod (ρ.prod P)) ρ := by
  let A := pastLaw ρ t
  have h₁ := (measurePreserving_prodAssoc A ρ (ρ.prod P)).comp
    ((split_film hc t).prod (MeasurePreserving.id (ρ.prod P)))
  have h₂ := (swap_tail ρ ρ P)
  have h₃ := (attach_mp hc d).comp (((MeasurePreserving.id ρ).prod hm).comp h₂)
  have h := (stitch_mp hc t).comp (((roll_past hc t k).prod h₃).comp h₁)
  convert h using 1
  funext p
  change openGap t d k m p = attachFilm t (roll k (early t p.1))
    (attachFilm d p.2.1 (m (late t p.1,p.2.2)))
  rw [roll_early,attach_early]
  rfl

def oneGap (s d : Time) (k : ℤ) (p : Film × Film) :=
  attachFilm s (roll k p.1) (attachFilm d p.2 (late s p.1))

lemma one_gap_mp (hc : MarkedClocks α ρ frames flags) (s d : Time) (k : ℤ) :
    MeasurePreserving (oneGap s d k) (ρ.prod ρ) ρ := by
  let A := pastLaw ρ s
  have h₁ := (measurePreserving_prodAssoc A ρ ρ).comp
    ((split_film hc s).prod (MeasurePreserving.id ρ))
  have h₂ := (attach_mp hc d).comp Measure.measurePreserving_swap
  have h := (stitch_mp hc s).comp (((roll_past hc s k).prod h₂).comp h₁)
  convert h using 1
  funext p
  change oneGap s d k p = attachFilm s (roll k (early s p.1)) (attachFilm d p.2 (late s p.1))
  rw [roll_early,attach_early]
  rfl

def expandFilm (t s d : Time) (k : ℤ) := openGap t d (k+k) (oneGap s d k)

lemma expand_mp (hc : MarkedClocks α ρ frames flags) (t s d : Time) (k : ℤ) :
    MeasurePreserving (expandFilm t s d k) (ρ.prod (ρ.prod ρ)) ρ :=
  gap_mp hc t d _ (one_gap_mp hc s d k)

end Chord

end TetrominoDeposition.Cell
