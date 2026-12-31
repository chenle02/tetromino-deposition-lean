/-
Le Chen. Reading shared parent paths and transforming the input. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ReverseFlow
public import TetrominoDeposition.Cell.ReadPrior
public import TetrominoDeposition.Graphical.Space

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

lemma reverse_parents (hn : good n) (b : Bits) (s T : Time)
    (h : Profile ℝ) (stay : Bool) (R : Bits) (y : ℤ) (k : ℕ) :
    bestParents (reflectCounts n) (reflectBits b) s T (fun x => h (-x)) stay (turnBits R)
      (-y,k) = -(bestParents n b s T h stay R (y,k)) := by
  have ha : arrival (reflectCounts n) (-y) T k = arrival n y T k := by
    simp [arrival,reflectCounts]
  have hb : reflectBits b (-y,k) = b (y,k) := by simp [reflectBits]
  have hr : turnBits R (-y,k) = !(R (y,k)) := by simp [turnBits,reflectBits]
  simp only [bestParents,ha,hb,hr,reverse_flow hn b s h,neg_add,neg_neg]
  exact reverse_move (b (y,k)) stay (R (y,k))
    (fun c => leftLim (fun t => flow realStep n (marks b) s h t (y+c)) (arrival n y T k))

lemma move_parents (hn : good n) (b : Bits) (s T : Time)
    (h : Profile ℝ) (stay : Bool) (R : Bits) (d y : ℤ) (k : ℕ) :
    bestParents (shift d n) (b ∘ bitShift d) s T (shift d h) stay (R ∘ bitShift d)
      (y-d,k) = bestParents n b s T h stay R (y,k) := by
  have ha : arrival (shift d n) (y-d) T k = arrival n y T k := by
    simp [arrival,shift]
  have hb : bitShift d (y-d,k) = (y,k) := by simp [bitShift]
  have he (t : Time) (c : ℤ) :
      flow realStep (shift d n) (marks (b ∘ bitShift d)) s (shift d h) t (y-d+c) =
      flow realStep n (marks b) s h t (y+c) := by
    rw [show marks (b ∘ bitShift d) = shiftMarks d (marks b) from rfl,
      translate_flow reads_real hn,shift,show y-d+c+d = y+c by omega]
  simp only [bestParents,ha,Function.comp_apply,hb,he]

end TetrominoDeposition.Cell
