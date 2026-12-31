/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.PieceGrid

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

variable {m : Marks} {i j : ℕ} {f : Finset ℝ} {X₀ K : ℝ}
  {sites gains : ℕ → ℤ} {rad err : ℕ → ℝ} {U₀ : ℕ → Set ℝ}

lemma grid_bound (hd : exactDepth n) (m : Marks) (d : Time) (ν : ℝ)
    (s : Time) (sites gains : ℕ → ℤ) (j : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ i < j, ∀ p ∈ gridSet n m d ν s sites gains i, |p| ≤ B := by
  induction j with
  | zero => exact ⟨0,le_rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ j ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨D,hD⟩ := finite_piece hd (le_self_add : gridTime s j ≤ gridTime s j+s)
      (sites j) (sites (j+1)) (gains j) m d ν
    refine ⟨max B D,hB.trans (le_max_left _ _),?_⟩
    intro i hi p hp
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · exact (h i hi p hp).trans (le_max_left _ _)
    unfold gridSet at hp
    rw [grid_succ] at hp
    exact (hD p hp).trans (le_max_right _ _)

lemma least_grid_bound (hd : exactDepth n) (m : Marks) (d : Time) (ν : ℝ)
    (s : Time) (sites gains : ℕ → ℤ) (j : ℕ) :
    ∃ Z, 0 ≤ Z ∧ (∀ i < j, ∀ p ∈ gridSet n m d ν s sites gains i, |p| ≤ Z) ∧
      ∀ D : ℝ, 0 ≤ D → (∀ i < j, ∀ p ∈ gridSet n m d ν s sites gains i, |p| ≤ D) → Z ≤ D := by
  let S := {p : ℝ | p = 0 ∨ ∃ i < j, ∃ q ∈ gridSet n m d ν s sites gains i, p = |q|}
  have h₀ : 0 ∈ S := .inl rfl
  have he (D : ℝ) (hD : 0 ≤ D) (h : ∀ i < j, ∀ p ∈ gridSet n m d ν s sites gains i,
      |p| ≤ D) : D ∈ upperBounds S := by
    rintro _ (rfl|⟨i,hi,p,hp,rfl⟩)
    · exact hD
    exact h i hi p hp
  obtain ⟨B,hB,h⟩ := grid_bound hd m d ν s sites gains j
  have hb : BddAbove S := ⟨B,he _ hB h⟩
  exact ⟨sSup S,le_csSup hb h₀,fun i hi p hp => le_csSup hb (.inr ⟨i,hi,p,hp,rfl⟩),
    fun D hD h => csSup_le ⟨0,h₀⟩ (he D hD h)⟩

end Chord

end TetrominoDeposition.Cell
