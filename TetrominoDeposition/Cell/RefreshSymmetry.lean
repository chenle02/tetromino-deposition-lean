/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FreshTest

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

lemma refresh_two_sided (hc : MarkedClocks α ρ frames flags)
    (h : WithinCost (ρ.prod ρ) (Y+Y) (refreshBound t s T w c)) :
    WithinCost (ρ.prod ρ) (4*Y)
      (fun p => |filmScore T w p.1-filmScore T w (refresh t s p.1 p.2)| ≤ c) := by
  have h' := h.pull (swap_film_mp hc t s)
  refine ((h.both h').relax (by linarith : Y+Y+(Y+Y) ≤ 4*Y)).mp ?_
  refine Eventually.of_forall ?_
  rintro ⟨f,g⟩ ⟨h₁,h₂⟩
  simp only [refreshBound,swapFilm,refresh_inverse] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

def outsideSame (t s l : Time) (f g : Film) :=
  early t f = early t g ∧ excerpt (t+s) l f = excerpt (t+s) l g

lemma refresh_equal (ht : t+s+l = T) (h : outsideSame t s l f g)
    (hf : readyFilm (refresh t s f z₀)) (hg : readyFilm (refresh t s g z₀)) (w : ℝ) :
    filmScore T w (refresh t s f z₀) = filmScore T w (refresh t s g z₀) := by
  have h₁ : early t (refresh t s f z₀) = early t (refresh t s g z₀) := by
    rw [refresh_early,refresh_early,h.1]
  have h₂ : excerpt t s (refresh t s f z₀) = excerpt t s (refresh t s g z₀) := by
    rw [refresh_middle,refresh_middle]
  have h₃ : excerpt (t+s) l (refresh t s f z₀) = excerpt (t+s) l (refresh t s g z₀) := by
    rw [(outside_refresh t s l f z₀).2,(outside_refresh t s l g z₀).2,h.2]
  exact (score_three hf hg ht h₁ h₂ h₃ w).antisymm
    (score_three hg hf ht h₁.symm h₂.symm h₃.symm w)

end Chord

end TetrominoDeposition.Cell
