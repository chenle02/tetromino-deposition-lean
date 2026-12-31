/-
Le Chen. Expected visits and hits under the parent flags. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripHitsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord

namespace StripHits

variable {Ω ι : Type*}

def tick (U : Set Ω) : Ω → ℝ := U.indicator (fun _ => 1)

lemma tick_sum (s : Finset ι) (G : ι → Set Ω) (ω : Ω)
    [DecidablePred (fun i => ω ∈ G i)] :
    (∑ i ∈ s, tick (G i) ω) = ((s.filter fun i => ω ∈ G i).card:ℝ) := by
  rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl fun i _ => by simp only [tick,indicator]

lemma zero_beyond {U F : Set Ω} (G : ι → Set Ω) (s : Finset ι) {ω : Ω}
    (h : ω ∉ U ∩ F) : (∑ i ∈ s, tick (U ∩ F ∩ G i) ω) = 0 := by
  exact Finset.sum_eq_zero fun i _ =>
    indicator_of_notMem (show ω ∉ U ∩ F ∩ G i from fun hw => h hw.1) _

lemma visits {U F : Set Ω} {E : ℤ → Set Ω} {ω : Ω} {m : ℕ}
    (K : ℕ) (hv : {k | ω ∈ E k}.Finite ∧ {k | ω ∈ E k}.ncard ≤ m) :
    (∑ k ∈ shifts K, tick (U ∩ F ∩ E k) ω) ≤ (m:ℝ) := by
  classical
  rw [tick_sum _ (fun k => U ∩ F ∩ E k)]
  apply Nat.cast_le.mpr
  let s := (shifts K).filter (fun k => ω ∈ U ∩ F ∩ E k)
  have h : (s : Set ℤ) ⊆ {k | ω ∈ E k} :=
    fun _ hk => (Finset.mem_filter.mp hk).2.2
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard h hv.1).trans hv.2

lemma hit_event [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ} {E M : ℤ → Set Ω}
    (h : ∀ k ∈ shifts K, NullMeasurableSet (E k) P ∧ NullMeasurableSet (M k) P) :
    NullMeasurableSet (stripHit K E M) P := by
  have he : stripHit K E M = ⋃ k ∈ shifts K, E k ∩ M k := by
    ext ω
    simp only [stripHit,mem_ofPred_eq,mem_iUnion,mem_inter_iff,exists_prop]
  rw [he]
  exact NullMeasurableSet.biUnion (Set.to_countable _) fun k hk =>
    (h k hk).1.inter (h k hk).2

end StripHits

end TetrominoDeposition.Cell
