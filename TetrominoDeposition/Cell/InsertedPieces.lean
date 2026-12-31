/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmOffsets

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

variable {m : ℤ} {b : Film}

lemma inserted_pieces (t s d l : Time) (m : ℤ) (f g b : Film) :
    let F := expandFilm t s d m (f,g,b)
    early t F = early t (roll (m+m) f) ∧ excerpt t d F = early d g ∧
    excerpt (t+d) s F = early s (roll m (late t f)) ∧
    excerpt (t+d+s) d F = early d b ∧
    excerpt (t+d+s+d) l F = excerpt (t+s) l f := by
  dsimp only [expandFilm,openGap,oneGap,excerpt]
  simp only [early_attach,← late_add,late_attach,and_self]

lemma join_five {z₁ z₂ z₃ z₄ : ℤ} {a b c i j : ℝ} (hf : readyFilm f)
    (ht : t+d+s+d+l = T)
    (h₀ : crossed (early t f) t z z₁ w a)
    (h₁ : crossed (excerpt t d f) d z₁ z₂ w b)
    (h₂ : crossed (excerpt (t+d) s f) s z₂ z₃ w c)
    (h₃ : crossed (excerpt (t+d+s) d f) d z₃ z₄ w i)
    (h₄ : crossed (excerpt (t+d+s+d) l f) l z₄ 0 w j) :
    a+b+c+i+j ≤ filmScore T w f := by
  subst T
  exact cross_score hf (cross_join hf (cross_join hf
    (cross_join hf (cross_join hf h₀ h₁) h₂) h₃) h₄)

lemma insert_path (ht : t+d+s+d+l = T)
    (hf : readyFilm (slide t s k f)) (hu : readyFilm (expandFilm t s d m (f,g,b)))
    (ho : threeCrossings (slide t s k f) t s l w z x y p q r)
    (h₁ : crossed (early d g) d (x+(m+m)) (x+(m-k)) w X)
    (h₂ : crossed (early d b) d (y+(m-k)) y w Y) :
    p+X+q+Y+r ≤ filmScore T w (expandFilm t s d m (f,g,b)) := by
  obtain ⟨h₀,h₃,h₄,h₅,h₆⟩ := inserted_pieces t s d l m f g b
  have hp := cross_begin_roll hf ho.1 (m+m)
  rw [← roll_early,slide_early,roll_early,← h₀] at hp
  have hq := shifted_middle (m:=m) hf ho.2.1
  have hr := ho.2.2
  rw [slide_suffix,← h₆] at hr
  rw [← h₃] at h₁
  rw [← h₄] at hq
  rw [← h₅] at h₂
  exact join_five hu ht hp h₁ hq h₂ hr

end Chord

end TetrominoDeposition.Cell
