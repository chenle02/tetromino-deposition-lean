/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FullGain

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

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ}

def inRange (n : Counts) (m : Marks) (d : Time) (ν Z : ℝ)
    (s t : Time) (x y k : ℤ) :=
  ∀ p ∈ piecePositions n m d ν s t x y k, |p| ≤ Z

lemma point_weight (n : Counts) (m : Marks) (t : Time) (x : ℤ) :
    0 ∈ weightsAt n m t t x x :=
  ⟨[],.stop fun _ h => ((not_lt.mpr h.2) h.1).elim⟩

lemma first_mem (ht : s ≤ t) (hk : k ∈ weightsAt n m s t x y) (d : Time) (ν : ℝ) :
    relativeSite d ν s x ∈ piecePositions n m d ν s t x y k :=
  ⟨s,⟨le_rfl,ht⟩,x,0,point_weight _ _ _ _,k,hk,by simp,by simp⟩

lemma last_mem (ht : s ≤ t) (hk : k ∈ weightsAt n m s t x y) (d : Time) (ν : ℝ) :
    relativeSite d ν t y ∈ piecePositions n m d ν s t x y k :=
  ⟨t,⟨ht,le_rfl⟩,y,k,hk,0,point_weight _ _ _ _,by simp,by simp⟩

lemma weight_add (hu : s ≤ u) (ht : u ≤ t) (hi : i ∈ weightsAt n m s u x z)
    (hj : j ∈ weightsAt n m u t z y) : i+j ∈ weightsAt n m s t x y := by
  obtain ⟨_,h₁⟩ := hi
  obtain ⟨_,h₂⟩ := hj
  exact ⟨_,join_route hu ht h₂ h₁⟩

lemma pay_add (b : ℝ) (x z y i j : ℤ) :
    piecePay b x y (i+j) = piecePay b x z i + piecePay b z y j := by
  unfold piecePay
  push_cast
  ring

end Chord

end TetrominoDeposition.Cell
