/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.InsertedPieces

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

def insertSuccess (f g b : Film) (t s d T : Time) (k m : ℤ) (v : ℝ → ℝ) (w h e : ℝ) :=
  filmScore T w (slide t s k f) + 2*(d:ℝ)*v w-2*(h+54*e) ≤
    filmScore (T+(d+d)) w (expandFilm t s d m (f,g,b))

lemma insert_test {m : ℤ} (ht : t+s+l = T)
    (hf : readyFilm (slide t s k f))
    (h₁ : tiltLoss v a d ((m:ℝ)+k) w ≤ h)
    (h₂ : tiltLoss v a d ((m:ℝ)-k) w ≤ h) (e : ℝ) :
    ∃ x₁ y₁ x₂ y₂ : ℤ,
      tiltLoss v a d ((x₁:ℝ)-y₁) w ≤ h ∧ tiltLoss v a d ((x₂:ℝ)-y₂) w ≤ h ∧
      ∀ g b, readyFilm g → readyFilm b → readyFilm (expandFilm t s d m (f,g,b)) →
        links g d v a e x₁ y₁ → links b d v a e x₂ y₂ → insertSuccess f g b t s d T k m v w h e := by
  obtain ⟨z,x,y,p,q,r,ho,he⟩ := cross_three hf ht w
  have h₃ : tiltLoss v a d (((x+(m+m):ℤ):ℝ)-(x+(m-k):ℤ)) w ≤ h := by
    convert h₁ using 2
    push_cast
    ring
  have h₄ : tiltLoss v a d (((y+(m-k):ℤ):ℝ)-y) w ≤ h := by
    convert h₂ using 2
    push_cast
    ring
  refine ⟨_,_,_,_,h₃,h₄,?_⟩
  intro g b hg hb hu hg' hb'
  obtain ⟨X,hX,h₅⟩ := links.cross hg hg' w
  obtain ⟨Y,hY,h₆⟩ := links.cross hb hb' w
  have ht' : t+d+s+d+l = T+(d+d) := by rw [← ht]; ac_rfl
  have hh := insert_path ht' hf hu ho hX hY
  unfold insertSuccess
  linarith only [hh,he,h₃,h₄,h₅,h₆]

end Chord

end TetrominoDeposition.Cell
