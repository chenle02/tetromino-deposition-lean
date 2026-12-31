/-
Le Chen. The returned contact read from a clock field. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateReturnWinner

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition Redraw

universe u

namespace LateReturn

def located (Z : Board) (k : ℤ) (r : Profile ℝ) (i : ℤ) (d : ℕ) (x : ℝ) : Prop :=
  (d:ℤ) < |i-k| ∧ Near Z k r x ∧
    ∀ j, Z j + (r j : Value) = (worth Z r : Value) → |i-j| ≤ (d:ℤ)

def returned (t s : Time) (y a i : ℤ) (d : ℕ) (x : ℝ) : Set ClockField :=
  {f | ∀ᶠ q : ℕ in atTop, located (score (race f t s y a q).original)
    (race f t s y a q).cut (reward f s q) i d x}

lemma returned_meas (t s : Time) (y a i : ℤ) (d : ℕ) (x : ℝ) :
    MeasurableSet (returned t s y a i d x) := by
  let F := fun (p : Race) (r : Profile ℝ) => located (score p.original) p.cut r i d x
  have e : returned t s y a i d x =
      ⋃ m : ℕ, ⋂ q : ℕ, ⋂ (_ : m ≤ q),
        {f | F (race f t s y a q) (reward f s q)} := by
    ext f
    simp only [returned, mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter, F]
  rw [e]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun _ => measurableSet_setOfPred.mpr (read_meas t s y a q F)

lemma located_congr {Z : Board} {r r' : Profile ℝ} (he : ∀ j, Z j ≠ ⊥ → r j = r' j)
    (k i : ℤ) (d : ℕ) (x : ℝ) : located Z k r i d x ↔ located Z k r' i d x := by
  have e : ∀ j, Z j + (r j : Value) = Z j + (r' j : Value) := by
    intro j
    by_cases hj : Z j = ⊥
    · simp [hj]
    rw [he _ hj]
  simp only [located, Near, worth_congr he, e]

/-- After returning to good original clocks the location bound works
for every maximizer, including the common choice. -/
lemma returned_line {n : Counts} {t s : Time} {y : ℤ} (hn : good n) (hst : s ≤ t)
    (b : Bits) (hy : 1 ≤ y) (a i : ℤ) (d : ℕ) (x : ℝ)
    (h : fieldOf n b ∈ returned t s y a i d x) :
    (d:ℤ) < |i - cut n (marks b) t s y a| ∧ Contact n (marks b) t s y a x ∧
    ∀ j, total n (marks b) t s y a j = ((best n (marks b) t y a : ℝ) : Value) →
      |i-j| ≤ (d:ℤ) := by
  obtain ⟨q, hq, ⟨hZ, hk⟩, hr⟩ :=
    (Filter.Eventually.and h ((stable_race hn hst b hy a).and (stable_reward hn hst b y a))).exists
  rw [hZ, hk, located_congr hr, located, near_contact hn hst, worth_eq (joint_best hn hst (marks b) y a)] at hq
  exact hq

end LateReturn

end TetrominoDeposition.Cell
