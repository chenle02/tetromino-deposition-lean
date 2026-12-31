/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.PieceProbability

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
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

def testBill (D p q : ℝ) (i : ℕ) := 4*(D*((1-share)^i)^p)^q

lemma bill_nonneg (hd : 0 ≤ D) (p q : ℝ) (i : ℕ) : 0 ≤ testBill D p q i := by
  have ht := rest_pos
  unfold testBill
  positivity

lemma pay_backwards {F : ℕ → ℤ → ℝ} {A : ℕ → ℤ → Prop} {j : ℕ}
    (B : ℕ → ℝ) (hb : ∀ i, 0 ≤ B i)
    (he : ∀ y, A j y → F j y ≤ 0)
    (hs : ∀ i, i < j → ∀ D : ℝ, 0 ≤ D →
      (∀ y, A (i+1) y → F (i+1) y ≤ D) → ∀ y, A i y → F i y ≤ B i+D) :
    ∀ y, A 0 y → F 0 y ≤ ∑ i ∈ Finset.range j, B i := by
  let U := fun n => ∑ i ∈ Finset.range n, B i
  have h : ∀ i ≤ j, ∀ y, A i y → F i y ≤ U j - U i := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => simpa using he
    | of_succ i hi ih =>
      have hd : 0 ≤ U j - U (i+1) :=
        sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hi) (fun i _ _ => hb i))
      intro y hy
      have hf := hs i hi _ hd ih y hy
      have hu : U (i+1) = U i+B i := Finset.sum_range_succ _ _
      linarith only [hu,hf]
  simpa [U] using h 0 (Nat.zero_le j)

lemma carry_end (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (hy : atBudget v a w e E s x t y) :
    P.real (carryFailure N M v a w e E s t t x y) ≤ 0 := by
  have h : carryFailure N M v a w e E s t t x y = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun ω hω => hω (deliver_instant (N ω) (marks (M ω)) t hy)
  rw [h,measureReal_empty]

end Chord

end TetrominoDeposition.Cell
