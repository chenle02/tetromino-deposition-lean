/-
Le Chen. Removing exits from a finite comparison on the line. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.ReachBudget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {n : Counts} {B : Bits} {t : Time} {i j y : ℤ} {p : Race}
  {u a b : ℝ} {w : List Launch} {q k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma line_projection (w : List Launch) (p : Race) :
    (w.foldl send p).original = applyPair p.original (keepOrdinary w) := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih =>
    rw [List.foldl_cons,ih]
    rcases z with ⟨_|i,e⟩ <;> rfl

lemma prefix_score (p : Race) (w : List Launch) (i : ℤ) :
    score p.original i ≤ score (w.foldl send p).original i := by
  induction w generalizing p with
  | nil => exact le_rfl
  | cons z w ih =>
    refine le_trans ?_ (ih (send p z))
    rcases z with ⟨_|j,e⟩
    · exact le_rfl
    · exact max_le_max (spread_floor _ _ _ _) (spread_floor _ _ _ _)

def fitsCut (q : ℕ) (p : Race) : Prop :=
  -(q:ℤ) - 1 ≤ p.cut ∧ p.cut ≤ (q:ℤ)

def remoteEmpty (q : ℕ) (p : Race) : Prop :=
  ∀ j : ℤ, j ≤ -(q:ℤ) ∨ (q:ℤ) ≤ j → score p.original j = ⊥

lemma one_barrier (ha : fitsCut q p) (hb : remoteEmpty q p) (z : Launch) :
    fitsCut q (send p z) := by
  rcases z with ⟨_|i,e⟩
  · exact ha
  unfold fitsCut at *
  change -(q:ℤ)-1 ≤ nextCut (score p.original) p.cut i e ∧
    nextCut (score p.original) p.cut i e ≤ (q:ℤ)
  unfold nextCut
  split
  next hp =>
    have h : p.cut < (q:ℤ) := lt_of_not_ge fun e => hp.2.2.1 (hb _ (Or.inr e))
    omega
  split
  next hp =>
    have h : -(q:ℤ) < p.cut+1 := lt_of_not_ge fun e => by
      have k := hp.2.2
      rw [hb _ (Or.inl e)] at k
      exact (not_lt_of_ge bot_le) k
    omega
  exact ha

lemma inside_barrier (ha : fitsCut q p) (hb : remoteEmpty q (w.foldl send p)) :
    inside (-q : ℤ) (2*q+2) p w := by
  induction w generalizing p with
  | nil =>
    intro u z v e
    simp at e
  | cons z w ih =>
    have he : remoteEmpty q p := fun j hj => le_bot_iff.mp
      ((prefix_score p (z::w) j).trans_eq (hb j hj))
    intro u z' v e
    cases u with
    | nil =>
      simp only [List.foldl_nil]
      unfold fitsCut at ha
      omega
    | cons a u =>
      obtain ⟨ez,ef⟩ := List.cons.inj e
      subst a
      exact ih (one_barrier ha he z) hb u z' v ef

end Competition

end TetrominoDeposition.Cell
