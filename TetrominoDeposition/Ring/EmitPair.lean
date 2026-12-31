/-
Le Chen. The two private proposals dominate a common proposal and a skip. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Prize

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Graphical

private lemma pair_indicator {p q r t : Prop} [Decidable p] [Decidable q]
    [Decidable r] [Decidable t] (hm : p → q ∧ r) (he : t ↔ q ∨ r) :
    (if t then (1 : ℝ) else 0) + (if p then 1 else 0) ≤
      (if q then 1 else 0) + (if r then 1 else 0) := by
  by_cases h : p
  · obtain ⟨hq,hr⟩ := hm h
    simp [h,hq,hr,he.mpr (Or.inl hq)]
  · by_cases hq : q <;> by_cases hr : r <;> norm_num [he,h,hq,hr]

variable {L : ℕ} [NeZero L]

/-- At the lower representative the false channel emits both launches.
At its twin it emits nothing. The true channels each emit one launch. -/
lemma emit_pair {A : Set (ZMod (2*L))} (hA : ∀ i, twin i ∈ A ↔ i ∈ A)
    {a : Mark} (ha : 5 ≤ L ∨ (3 ≤ L ∧ isCell a)) (hp : PairInsertion)
    (v : Option Visit) (f g : Surface (2*L)) (s : ℝ) (u w : List (Letter (2*L)))
    (i : ZMod (2*L)) :
    let F := fun j b => prize v f g s (u ++ emit A ((j,b),a) ++ w)
    F i false + F (twin i) false ≤ F i true + F (twin i) true := by
  classical
  intro F
  have lower (j : ZMod (2*L)) (hj : j.val < (twin j).val) :
      F j false + F (twin j) false ≤ F j true + F (twin j) true := by
    by_cases hin : j ∈ A
    · have ht := (hA j).mpr hin
      have h := hp L (j,a) ha v f g s u w
      have hprize : prize v f g s (u ++ [(j,a),duplicate (j,a)] ++ w) +
          prize v f g s (u ++ w) ≤
          prize v f g s (u ++ [(j,a)] ++ w) +
          prize v f g s (u ++ [duplicate (j,a)] ++ w) := by
        unfold prize
        exact pair_indicator h.1 h.2
      simpa [F,emit,hin,ht,twin_twin,hj,hj.not_gt,duplicate] using hprize
    · have ht := mt (hA j).mp hin
      simp [F,emit,hin,ht]
  have hne : i.val ≠ (twin i).val := (ZMod.val_injective (2*L)).ne (twin_ne i).symm
  rcases lt_or_gt_of_ne hne with h|h
  · exact lower i h
  · have hh := lower (twin i) (by rw [twin_twin]; exact h)
    rw [twin_twin, add_comm (F (twin i) false), add_comm (F (twin i) true)] at hh
    exact hh

end TetrominoDeposition.Ring
