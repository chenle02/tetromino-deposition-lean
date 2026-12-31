/-
Le Chen. P:sh-chord A3, Chapter 20. Measure preserving operations on independent full records.
Both inserted pieces have duration d, including when the translated interval is empty. Adapted
from Cell/FilmSwap, FilmRefresh and FilmExpansion.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Law

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

/-- Exchange an initial interval of the two independent films. -/
def swapInitial (s : Time) (p : Film × Film) :=
  (attachFilm s p.2 (late s p.1),attachFilm s p.1 (late s p.2))

lemma swap_initial_mp (hc : Inputs μ ρ frames labels) (s : Time) :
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

lemma swap_film_mp (hc : Inputs μ ρ frames labels) (t s : Time) :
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

lemma refresh_mp (hc : Inputs μ ρ frames labels) (t s : Time) :
    MeasurePreserving (fun p : Film × Film => refresh t s p.1 p.2) (ρ.prod ρ) ρ :=
  measurePreserving_fst.comp (swap_film_mp hc t s)

lemma refresh_early (t s : Time) (f g : Film) :
    early t (refresh t s f g) = early t f := early_attach t f _

lemma refresh_late (t s : Time) (f g : Film) :
    late (t+s) (refresh t s f g) = late (t+s) f := by
  rw [← late_add t s (refresh t s f g),refresh,late_attach,late_attach]

lemma refresh_middle (t s : Time) (f g : Film) :
    excerpt t s (refresh t s f g) = early s g := by
  rw [excerpt,refresh,late_attach,early_attach]

lemma refresh_inverse (t s : Time) (f g : Film) :
    refresh t s (refresh t s f g) (attachFilm s (late t f) (late s g)) = f := by
  rw [refresh,refresh_late,← attach_early t (refresh t s f g),refresh_early,
    ← attach_early s (attachFilm s _ _),early_attach,attach_early,attach_early,
    ← late_add,attach_late,attach_late]

/-- Keep a translated prefix, insert a fresh film for duration d,
then use a transformation of the remaining film and independent data. -/
def openGap (t d : Time) (k : ℤ) (m : Film × Ω → Film) (p : Film × Film × Ω) :=
  attachFilm t (roll k p.1) (attachFilm d p.2.1 (m (late t p.1,p.2.2)))

lemma gap_mp (hc : Inputs μ ρ frames labels) (t d : Time) (k : ℤ)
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

lemma one_gap_mp (hc : Inputs μ ρ frames labels) (s d : Time) (k : ℤ) :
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

lemma expand_mp (hc : Inputs μ ρ frames labels) (t s d : Time) (k : ℤ) :
    MeasurePreserving (expandFilm t s d k) (ρ.prod (ρ.prod ρ)) ρ :=
  gap_mp hc t d _ (one_gap_mp hc s d k)

end TetrominoDeposition.Sh.Link.MarkReplace
