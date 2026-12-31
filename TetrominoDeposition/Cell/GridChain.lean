/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GridBound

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

lemma grid_triangle (x y : ℝ) : |x|-|y| ≤ |x-y| := by
  have h := abs_add_le (x-y) y
  rw [sub_add_cancel] at h
  linarith

lemma grid_chain (q : ℕ → ℝ)
    (hs : ∀ i < j, q i ∈ U₀ i)
    (hr : ∀ i < j, ∀ p ∈ U₀ i, |p-q (i+1)| ≤ rad i) :
    ∀ i < j, ∀ p ∈ U₀ i, |p| ≤ (∑ u ∈ Finset.range j, rad u) + |q j| := by
  induction j with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ j ih =>
    have he : |q j| ≤ rad j+|q (j+1)| :=
      sub_le_iff_le_add.mp ((grid_triangle (q j) (q (j+1))).trans
        (hr j (Nat.lt_succ_self j) _ (hs j (Nat.lt_succ_self j))))
    intro i hi p hp
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|heq
    · have h := ih (fun k hk => hs k (Nat.lt_succ_of_lt hk))
        (fun k hk => hr k (Nat.lt_succ_of_lt hk)) i hi p hp
      linarith only [h,he]
    subst i
    have h₁ := hr _ hi p hp
    have h₂ : 0 ≤ ∑ u ∈ Finset.range j, rad u := by
      refine Finset.sum_nonneg fun k hk => ?_
      have hk' := Nat.lt_succ_of_lt (Finset.mem_range.mp hk)
      exact (abs_nonneg _).trans (hr k hk' _ (hs k hk'))
    linarith only [h₁,h₂,grid_triangle p (q (j+1))]

lemma grid_diameter (p q y r : ℝ) (hp : |p-y| ≤ r) (hq : |q-y| ≤ r) :
    |p-q| ≤ 2*r := by
  rw [abs_le] at hp hq ⊢
  constructor <;> linarith

end Chord

end TetrominoDeposition.Cell
