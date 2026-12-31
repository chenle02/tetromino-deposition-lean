/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmCross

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

def threeCrossings (f : Film) (t s l : Time) (w : ℝ) (z x y : ℤ) (p q r : ℝ) :=
  crossed (early t f) t z x w p ∧ crossed (excerpt t s f) s x y w q ∧
    crossed (excerpt (t+s) l f) l y 0 w r

lemma cross_three (hf : readyFilm f) (ht : t+s+l = T) (w : ℝ) :
    ∃ z x y p q r, threeCrossings f t s l w z x y p q r ∧ filmScore T w f ≤ p+q+r := by
  subst T
  obtain ⟨z,hz⟩ := cross_start hf (t+s+l) w
  obtain ⟨y,p,r,h₁,h₂,h₃⟩ := cross_cut hf hz
  obtain ⟨x,a,b,h₄,h₅,h₆⟩ := cross_cut hf h₁
  exact ⟨z,x,y,a,b,r,⟨h₄,h₅,h₂⟩,h₃.trans (add_le_add_left h₆ _)⟩

lemma bound_three (hf : readyFilm f) (ht : t+s+l = T)
    (h : threeCrossings f t s l w z x y p q r) : p+q+r ≤ filmScore T w f := by
  subst T
  exact cross_score hf (cross_join hf (cross_join hf h.1 h.2.1) h.2.2)

lemma outside_refresh (t s l : Time) (f g : Film) :
    early t (refresh t s f g) = early t f ∧
    excerpt (t+s) l (refresh t s f g) = excerpt (t+s) l f :=
  ⟨refresh_early _ _ _ _,congrArg (early l) (refresh_late t s f g)⟩

lemma score_three (hf : readyFilm f) (hg : readyFilm g) (ht : t+s+l = T)
    (h₀ : early t f = early t g) (h₁ : excerpt t s f = excerpt t s g)
    (h₂ : excerpt (t+s) l f = excerpt (t+s) l g) (w : ℝ) :
    filmScore T w f ≤ filmScore T w g := by
  obtain ⟨z,x,y,p,q,r,h,h'⟩ := cross_three hf ht w
  apply h'.trans
  apply bound_three (z:=z) (x:=x) (y:=y) hg ht
  rwa [threeCrossings,← h₀,← h₁,← h₂]

end Chord

end TetrominoDeposition.Cell
