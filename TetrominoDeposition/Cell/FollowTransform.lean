/-
Le Chen. Reading shared parent paths and transforming the input. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.TransformChoices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

variable {stay : Bool} {R : Bits} {h : Profile ℝ} {T : Time} {g : Mark}

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
  {H : Ω → Profile ℝ} {F : Ω → Parents} {W : Ω → Set Time}

lemma follows_selected (hf : follows n C w y l) : (selected n C w y).1 = l := by
  classical
  have he : ∃ m, follows n C w y m := ⟨l,hf⟩
  rw [selected,dite_eq_left he]
  exact follows_unique he.choose_spec hf

lemma follows_reverse (hf : follows n C w y l)
    (hd : ∀ i k, D (-i,k) = -(C (i,k))) :
    follows (reflectCounts n) D w (-y) (l.map Neg.neg) := by
  induction l generalizing w y with
  | nil =>
    simp only [List.map_nil,follows,ring,reflectCounts,neg_neg] at hf ⊢
    exact hf
  | cons c l ih =>
    obtain ⟨u,hu,hg,hm,rfl,ht⟩ := hf
    have he : reflectCounts n (-y) = n y := by simp [reflectCounts]
    refine ⟨u,hu,?_,?_,?_,?_⟩
    · rwa [ring,he]
    · simpa only [ring,he] using hm
    · rw [he,hd]
    · simpa only [neg_add] using ih ht

lemma follows_move (d : ℤ) (hf : follows n C w y l)
    (hd : ∀ i k, D (i-d,k) = C (i,k)) :
    follows (shift d n) D w (y-d) l := by
  induction l generalizing w y with
  | nil =>
    simp only [follows,ring,shift,sub_add_cancel] at hf ⊢
    exact hf
  | cons c l ih =>
    obtain ⟨u,hu,hg,hm,rfl,ht⟩ := hf
    have he : shift d n (y-d) = n y := by simp [shift]
    refine ⟨u,hu,?_,?_,?_,?_⟩
    · rwa [ring,he]
    · simpa only [ring,he] using hm
    · rw [he,hd]
    · rw [show y-d+C (y,leftLim (n y) u) = y+C (y,leftLim (n y) u)-d by omega]
      exact ih ht

end TetrominoDeposition.Cell
