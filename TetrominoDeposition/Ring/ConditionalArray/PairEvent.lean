/-
Le Chen. Transfer of one lifted event to the ordinary and doubled arrays. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.LowerConnections
public import TetrominoDeposition.Ring.ConditionalArray.Projection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Passages

open Graphical Lift Confined Box Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {L : ℕ} [NeZero L]
  {B : ℝ → ℝ} {v K p A D r T t₀ a b R F c : ℝ} {s t : Time} {j : ℕ}

attribute [local instance] Lift.wordSpace Lift.wordSingleton

omit [IsProbabilityMeasure P] in
lemma pairs_meas (hm : MarkedClocks α P N M) (L : ℕ) [NeZero L] (s t : Time) (m e : ℝ) :
    let W := fun ω => sliceWord L (N ω) (M ω) s t
    MeasurableSet {ω | allPairs (W ω) m e} ∧
      MeasurableSet {ω | allPairs (doubled (W ω)) m e} := by
  intro W
  exact ⟨dropped_event hm L s t (fun w => allPairs w m e),
    dropped_event hm L s t (fun w => allPairs (doubled w) m e)⟩

lemma pair_event (hm : MarkedClocks α P N M) (hL : 3 ≤ L)
    (s t : Time) {m e d H ε : ℝ} (hH : 0 ≤ H) (he : e ≤ H) (hd : d ≤ H)
    (hu : P.real {ω | ¬ whole (sliceWord L (N ω) (M ω) s t) m e} ≤ ε/2)
    (hl : P.real {ω | ¬ across (sliceWord L (N ω) (M ω) s t) (m-d)} ≤ ε/2) :
    let W := fun ω => sliceWord L (N ω) (M ω) s t
    let G := {ω | allPairs (W ω) m H}
    let U := {ω | allPairs (doubled (W ω)) m H}
    MeasurableSet G ∧ MeasurableSet U ∧ 1 - ε ≤ P.real G ∧ 1 - ε ≤ P.real U := by
  intro W G U
  obtain ⟨mg,mu⟩ := pairs_meas hm L s t m H
  have good (ω : Ω) (h : whole (W ω) m e) (h' : across (W ω) (m-d)) :
      ω ∈ G ∧ ω ∈ U := by
    apply (h.raise he).pairs hL (window_fits hL (N ω) (M ω) s t) _ hH
    · intro x y hx hy
      obtain ⟨q,V,path,hq⟩ := h' x y hx hy
      exact ⟨q,V,path,(sub_le_sub_left hd _).trans hq⟩
    · intro a ha
      exact word_cells L (N ω) (M ω) t a (List.mem_of_mem_drop ha)
  have per (A : Set Ω) (ma : MeasurableSet A) (sub : G ∩ U ⊆ A) : 1-ε ≤ P.real A := by
    have hbad : P.real Aᶜ ≤ ε := by
      refine le_trans (measureReal_mono ?_ (measure_ne_top P _))
        ((measureReal_union_le _ _).trans ((add_le_add hu hl).trans_eq (add_halves _)))
      intro ω bad
      by_contra none
      exact bad (sub (good ω (of_not_not fun n => none (Or.inl n))
        (of_not_not fun n => none (Or.inr n))))
    rw [measureReal_compl ma,probReal_univ] at hbad
    linarith only [hbad]
  exact ⟨mg,mu,per G mg inter_subset_left,per U mu inter_subset_right⟩

end TetrominoDeposition.Ring.Passages
