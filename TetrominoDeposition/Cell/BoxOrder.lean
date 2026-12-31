/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.BoxSlots

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J A D : List Slot} {z : Slot} {Λ : Finset ℤ}
  {x : TrialField} {δ : unitInterval}

lemma time_lt_sorted (F : Finset Slot) (f : Slot → Time) (hi : InjOn f F) :
    ∃ J : List Slot, (∀ z, z ∈ J ↔ z ∈ F) ∧ J.Pairwise fun i j => f i < f j := by
  let R := fun i j => f i ≤ f j
  have : Std.Total R := ⟨fun i j => le_total (f i) (f j)⟩
  have : IsTrans Slot R := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
  let : DecidableRel R := fun i j => inferInstanceAs (Decidable (f i ≤ f j))
  let L := F.toList.mergeSort (R · ·)
  have he (z : Slot) : z ∈ L ↔ z ∈ F := by simp [L]
  have hd : L.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr F.nodup_toList
  have hp : L.Pairwise R := List.pairwise_mergeSort' R _
  refine ⟨L,he,(hp.and hd).imp_of_mem ?_⟩
  intro i j hi' hj' hij
  exact lt_of_le_of_ne hij.1 fun h => hij.2 (hi ((he i).mp hi') ((he j).mp hj') h)

lemma chronology_exists (hn : good n) (Λ : Finset ℤ) (r T : Time) :
    ∃ J, chronology Λ r T n J := by
  have hi : InjOn (stamp (candidates n) T) (slotSet Λ r T n) := by
    intro a ha b hb
    exact stamp_injective (candidates_good hn).1 (mem_slotSet.mp ha).2.2 (mem_slotSet.mp hb).2.2
  obtain ⟨J,he,hp⟩ := time_lt_sorted _ _ hi
  exact ⟨J,fun z => (he z).trans mem_slotSet,hp⟩

end TetrominoDeposition.Cell
