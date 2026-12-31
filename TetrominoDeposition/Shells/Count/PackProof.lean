/-
Le Chen. Output multiplicity and persistence away from the changed box. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.PackNear

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

variable {I : Type} [Fintype I] {N r B W C : ℝ} {D : ℕ} {z : I → Centre}
  {Y : Type*}

open scoped Classical

def overlapIndices (r W : ℝ) (z : I → Centre) (j : I) : Finset I :=
  Finset.univ.filter fun i => Overlaps r W (z i) (z j)

lemma mem_overlapIndices {i j : I} :
    i ∈ overlapIndices r W z j ↔ Overlaps r W (z i) (z j) := by simp [overlapIndices]

lemma overlap_card (hC : 10 ≤ C) (hr : 0 < r) (hW : 2 ≤ W) (hp : Packed N r W D z)
    (j : I) : (overlapIndices r W z j).card ≤ packCount C D :=
  pack_rectangle hr hW hp _ (z j)
    fun _ hi => overlap_near hC hr hW (mem_overlapIndices.mp hi)

lemma after_sum (_hC : 10 ≤ C) (hr : 0 < r) (hW : 2 ≤ W) (hp : Packed N r W D z)
    (X : AxisZ) (b : Rewards) {w : AxisZ × Y} {F : Centre → Set (AxisZ × Y)}
    (hf : ∀ i, w ∈ F (z i) → AfterTest N r B W C (z i) X b) :
    (∑ i, (F (z i)).indicator (fun _ => (1:ℝ≥0∞)) w) ≤ (packCount C D : ℝ≥0∞) := by
  simp only [Set.indicator,Finset.sum_boole]
  apply Nat.cast_le.mpr
  let J := Finset.univ.filter fun i => w ∈ F (z i)
  change J.card ≤ _
  rcases J.eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp [h]
  exact pack_rectangle hr hW hp J (z j) fun i hi =>
    after_near hr (hf i (Finset.mem_filter.mp hi).2) (hf j (Finset.mem_filter.mp hj).2)

lemma tally_le (hC : 10 ≤ C) (hr : 0 < r) (hW : 2 ≤ W) (hp : Packed N r W D z)
    (j : I) {w w' : AxisZ × Y} {G G' : Centre → Set AxisZ}
    {E E' : Centre → Set (AxisZ × Y)}
    (ht : ∀ i, ¬ Overlaps r W (z i) (z j) →
      w ∈ E (z i) ∩ Prod.fst ⁻¹' G (z i) → w' ∈ E' (z i) ∩ Prod.fst ⁻¹' G' (z i)) :
    tally G E z w ≤ tally G' E' z w' + packCount C D := by
  let J := Finset.univ.filter fun i => w ∈ E (z i) ∩ Prod.fst ⁻¹' G (z i)
  let J' := Finset.univ.filter fun i => w' ∈ E' (z i) ∩ Prod.fst ⁻¹' G' (z i)
  have hs : J ⊆ J' ∪ overlapIndices r W z j := by
    intro i hi
    by_cases ho : Overlaps r W (z i) (z j)
    · exact Finset.mem_union.mpr (.inr (mem_overlapIndices.mpr ho))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,ht i ho (Finset.mem_filter.mp hi).2⟩))
  simp only [tally,Set.indicator,Finset.sum_boole,← Nat.cast_add]
  exact Nat.cast_le.mpr ((Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add le_rfl (overlap_card hC hr hW hp j))))

end TetrominoDeposition.Shells.Count
