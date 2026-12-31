/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.InverseSquareSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

/-- Tests over intervals of length J, with multiplier p. -/
def stripHigh (N : Ω → Counts) (M : Ω → Bits) (v : ℝ → ℝ) (t s : Time)
    (w J e X : ℝ) :=
  highOutputs N M t s w (fun z => (z:ℝ) ∈ Icc X (X+J)) ((s:ℝ)*v w+56*e)

def stripBound (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (v : ℝ → ℝ) (s : Time) (w J e B : ℝ) :=
  ∀ (t : Time) (X p : ℝ), 1 ≤ p →
    P.real (stripHigh N M v t s w J (p*e) X)*p^2 ≤ B

lemma spatial_index (hJ : 0 < J) (hr : |Y-X| ≤ Z) :
    ∃ i : ℕ, ((i:ℝ)+1 ≤ 1+Z/J) ∧
      (Y ∈ Icc (X+i*J) (X+i*J+J) ∨ Y ∈ Icc (X-(i+1:ℝ)*J) (X-(i+1:ℝ)*J+J)) := by
  let i := ⌊|Y-X|/J⌋₊
  have hi : (i:ℝ) ≤ |Y-X|/J := Nat.floor_le (div_nonneg (abs_nonneg _) hJ.le)
  have hl := (le_div_iff₀ hJ).mp hi
  have hu : |Y-X| < ((i:ℝ)+1)*J := (div_lt_iff₀ hJ).mp (Nat.lt_floor_add_one _)
  refine ⟨i,by linarith only [hi,div_le_div_of_nonneg_right hr hJ.le],?_⟩
  rcases le_total X Y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hl hu
    left
    constructor <;> linarith only [hl,hu]
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hl hu
  right
  constructor <;> linarith only [hl,hu]

end Chord

end TetrominoDeposition.Cell
