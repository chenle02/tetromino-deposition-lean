module

public import TetrominoDeposition.Ring.Trial

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped ENNReal

variable {L : ℕ} [NeZero L] {n : Counts} {u T : Time} {i : ZMod L}
  {s : Finset ℕ} {j : ℕ} {D : Set (Time → ℕ)} {v : ℕ → ZMod L}

lemma trial_selected (hn : regular n) (hf : ring n i.val u) (hu : u ≤ T)
    (hs : ∀ k ∈ s, k < j) (h : (sites L n,u) ∈ trial j s v D) :
    sites L n ∈ selected j s v D T i := by
  obtain ⟨hd,hv,he⟩ := (trial_iff (i:=i) hn hf hs v D).mp h
  refine ⟨hd,hv,?_,?_⟩
  · have hb := total_mono L hn hu
    rw [total_jump (i:=i) hn hf,he] at hb
    exact hb
  · rw [← he,anchor_jump (i:=i) hn hf]

lemma selected_trial (hn : regular n) (hs : ∀ k ∈ s, k < j)
    (h : sites L n ∈ selected j s v D T i) :
    ∃ u ≤ T, ring n i.val u ∧ (sites L n,u) ∈ trial j s v D := by
  obtain ⟨hd,hv,hj,ha⟩ := h
  obtain ⟨u,hu,b,hb,he⟩ := jump_of_rank hn hj
  have eq := anchor_jump (i:=b) hn hb
  rw [he,ha] at eq
  subst b
  exact ⟨u,hu,hb,(trial_iff (i:=i) hn hb hs v D).mpr ⟨hd,hv,he⟩⟩

/-- Among the arrivals at i, at most one can have the prescribed total
rank. The sum is precisely the indicator that i wins this rank. -/
lemma distinguish (hn : regular n) (hs : ∀ k ∈ s, k < j)
    (v : ℕ → ZMod L) (D : Set (Time → ℕ)) (T : Time) (i : ZMod L) :
    (∑ k ∈ Finset.range (n i.val T), (trial j s v D).indicator (fun _ => (1:ℝ≥0∞))
      (sites L n,arrival n i.val T k)) =
    (selected j s v D T i).indicator (fun _ => (1:ℝ≥0∞)) (sites L n) := by
  by_cases h : sites L n ∈ selected j s v D T i
  · obtain ⟨u,hu,hf,he⟩ := selected_trial hn hs h
    obtain ⟨hk,eq⟩ := arrival_of_ring hn hf hu
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hk),eq,indicator_of_mem he,
      indicator_of_mem h]
    intro k km kne
    apply indicator_of_notMem
    intro ht
    obtain ⟨hf',ek⟩ := arrival_spec hn (Finset.mem_range.mp km)
    have ep := prior_unique (i:=i) hn hf' hf (ht.2.2.trans he.2.2.symm)
    exact kne (ek.symm.trans (congrArg (leftLim (n i.val)) ep))
  · rw [indicator_of_notMem h]
    refine Finset.sum_eq_zero fun k hk => indicator_of_notMem ?_ _
    exact fun he => h (trial_selected (i:=i) hn
      (arrival_spec hn (Finset.mem_range.mp hk)).1 (arrival_horizon _ _ _ _) hs he)

end TetrominoDeposition.Ring
