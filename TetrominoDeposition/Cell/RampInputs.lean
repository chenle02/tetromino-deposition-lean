/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SlideCopy

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

def pieceLaw (α : unitInterval) (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (T : Time) (w D A R π : ℝ) (Y : Time → ℝ) :=
  let U := fun ω => (N ω,marks (M ω))
  let F := recordScore T w ∘ U
  ∀ s : Time, (T:ℝ)/R ≤ (s:ℝ) → ∀ i j : ℕ, i < j → (j:Time)*s = T →
    let t := (i:Time)*s
    ∀ (N' : Ω → Counts) (M' : Ω → Bits), MarkedClocks α P N' M' →
      let U' := fun ω => (N' ω,marks (M' ω))
      (∀ᵐ ω ∂P, clipRecord 0 t (U ω) = clipRecord 0 t (U' ω) ∧
        clipRecord (t+s) (T-(t+s)) (U ω) = clipRecord (t+s) (T-(t+s)) (U' ω)) →
      P.real {ω | D*A*Y s < |F ω-recordScore T w (U' ω)|} ≤ R^(-(11000:ℝ))*π

def slideLaw (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (T : Time) (w D A R π : ℝ) (Y W : Time → ℝ) :=
  let U := fun ω => (N ω,marks (M ω))
  let F := recordScore T w ∘ U
  ∀ t s l d : Time, t+s ≤ T → (T:ℝ)/R ≤ (l:ℝ) →
    (l:ℝ)*A^2000 ≤ (T:ℝ) → (d:ℝ) = (l:ℝ)*A^800 →
    ∀ k : ℤ, |(k:ℝ)| ≤ A^300*(⌈W l⌉₊:ℝ) →
      let G := recordScore T w ∘ slideRecord t s k ∘ U
      let Q := P.prod (P.prod P)
      IdentDistrib G F P P ∧
        ∃ F' : Ω × Ω × Ω → ℝ, IdentDistrib F' F Q P ∧
          Q.real {ω | F' ω+D*A*Y d < max (F ω.1) (G ω.1)} ≤ R^(-(10500:ℝ))*π

end Chord

end TetrominoDeposition.Cell
