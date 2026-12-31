/-
Le Chen. The gain comparison on a fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshExtensionTarget
public import TetrominoDeposition.Cell.FilmCross

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace FreshExtension

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}
  {f z : Film} {x y j : ℤ} {d s T : Time} {g : ℝ → ℝ}
  {a u ν k X S W R θ A C m q ε η : ℝ}

def gain (u : ℝ) (x : ℤ) (d : Time) := scoreFromZero frames (marks ∘ flags) .output u x d

lemma gain_eq (u : ℝ) (x : ℤ) (d : Time) (f : Film) :
    gain u x d f = lineScore (frames f) f.val.2 x (initialWindow d) .output u := by
  unfold gain scoreFromZero
  rw [comp_apply,← show f.val.2 = marks (flags f) from funext f.property.2]

lemma gain_pos (hf : readyFilm f) (u : ℝ) (x : ℤ) (d : Time) :
    0 ≤ gain u x d f := by
  rw [gain_eq]
  exact lineScore_nonneg hf.1 hf.2

lemma append (hf : readyFilm f) (hz : readyFilm z)
    (ha : readyFilm (attachFilm d f z)) (ht : d+s = T)
    (hj : j ∈ weightsAt (frames z) (marks (flags z)) 0 s x y) (u : ℝ) :
    gain u x d f + ((j:ℝ)+u*((x:ℝ)-y)) ≤ gain u y T (attachFilm d f z) := by
  subst T
  rw [gain_eq,gain_eq]
  rw [← show z.val.2 = marks (flags z) from funext z.property.2] at hj
  have hw := winning_leg hf.1 hf.2 f.val.2 (initialWindow d) x .output u
  have hl : leg (frames z) z.val.2 0 s x y u ((j:ℝ)+u*((x:ℝ)-y)) :=
    ⟨j,best_weight hz.1 bot_le hj,rfl⟩
  have h₁ := (cross_early (t:=d) hf).mpr hw
  have h₂ := (cross_early hz).mpr hl
  rw [← early_attach d f z] at h₁
  have h₃ := cross_join (s:=s) ha h₁ (by rw [excerpt,late_attach]; exact h₂)
  exact ((cross_early ha).mp h₃).to_output (v:=initialWindow (d+s)) ha.1 ha.2

end FreshExtension

end TetrominoDeposition.Cell
