/-
Le Chen. P:sh-chord A3, Chapter 20. The same five pieces compare the expanded record to each
original choice of middle translation. This argument allows t, s or l to vanish. Adapted from
Cell/FilmOffsets and InsertedPieces.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Cross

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

lemma roll_sum (k z : ℤ) (f : Film) : roll z (roll k f) = roll (z+k) f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    simp only [roll,shift]
    rw [show i + -z + -k = i + -(z+k) by omega]
  funext p
  simp only [roll,shiftMarks]
  rw [show p.1 + -z + -k = p.1 + -(z+k) by omega]

lemma roll_zero (f : Film) : roll 0 f = f := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    simp [roll,shift]
  funext p
  simp [roll,shiftMarks]

lemma slide_zero (t s : Time) (f : Film) : slide t s 0 f = f := by
  rw [slide,turnEarly,roll_zero,attach_late,attach_late]

lemma slide_suffix (t s l : Time) (k : ℤ) (f : Film) :
    excerpt (t+s) l (slide t s k f) = excerpt (t+s) l f :=
  congrArg (early l) (slide_late _ _ _ _)

lemma shifted_middle {m : ℤ} (hf : readyFilm (slide t s k f))
    (h : crossed (excerpt t s (slide t s k f)) s x y w p) :
    crossed (early s (roll m (late t f))) s (x+(m-k)) (y+(m-k)) w p := by
  have hh := crossed.roll hf h (m-k)
  rw [slide_middle,roll_sum,sub_add_cancel,excerpt,roll_early] at hh
  exact hh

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

end TetrominoDeposition.Sh.Link.MarkReplace
