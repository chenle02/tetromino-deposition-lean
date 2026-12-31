/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SuccessCost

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

def trimBound (f : Film) (T d : Time) (w V e : ℝ) :=
  filmScore (T+(d+d)) w f ≤ filmScore T w (late (d+d) f)+2*(d:ℝ)*V+e

def translatedTest (t s d T : Time) (k m : ℤ) (w c : ℝ) (p : Film × Film × Film) :=
  max (filmScore T w p.1) (filmScore T w (slide t s k p.1)) ≤
    filmScore T w (late (d+d) (expandFilm t s d m p))+c

lemma compare_extension {m : ℤ} (hc : MarkedClocks α ρ frames flags)
    (ht : t+s+l = T) (hl : uniformLinks ρ d v a w h e Y) (hy : 0 ≤ Y)
    (h₀ : tiltLoss v a d m w ≤ h)
    (h₁ : tiltLoss v a d ((m:ℝ)+k) w ≤ h)
    (h₂ : tiltLoss v a d ((m:ℝ)-k) w ≤ h)
    (hu : WithinCost ρ (Y+Y) (fun f => trimBound f T d w (v w) c)) :
    WithinCost (ρ.prod (ρ.prod ρ)) (6*Y) (translatedTest t s d T k m w (2*(h+54*e)+c)) := by
  have hh := insert_cost (k:=0) (m:=m) hc ht (by simpa using h₀) (by simpa using h₀) hl hy
  have hj := insert_cost hc ht h₁ h₂ hl hy
  have h₃ := hu.pull (expand_mp hc t s d m)
  refine (((hh.both hj).both h₃).relax (by linarith :
    Y+Y+(Y+Y)+(Y+Y) ≤ 6*Y)).mp ?_
  refine Eventually.of_forall ?_
  rintro ⟨f,g,b⟩ ⟨⟨hx,hy'⟩,hz⟩
  simp only [insertSuccess,slide_zero,trimBound] at hx hy' hz
  unfold translatedTest
  simp only
  apply max_le <;> linarith only [hx,hy',hz]

end Chord

end TetrominoDeposition.Cell
