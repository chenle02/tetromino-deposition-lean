module

public import TetrominoDeposition.Ring.Past

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped ENNReal

variable {L : ℕ} [NeZero L] {n : Counts} {u : Time} {i : ZMod L}
  {s : Finset ℕ} {j : ℕ} {D : Set (Time → ℕ)}

/-- Test the entire total clock and any specified subset of the earlier
ranks. The distinguished jump itself has exactly j predecessors. -/
def trial (j : ℕ) (s : Finset ℕ) (v : ℕ → ZMod L) (D : Set (Time → ℕ)) :
    Set (SiteCounts L × Time) :=
  {p | total p.1 ∈ D ∧ (∀ k ∈ s, anchor (past p.1 p.2) k = v k) ∧ prior p.1 p.2 = j}

def selected (j : ℕ) (s : Finset ℕ) (v : ℕ → ZMod L) (D : Set (Time → ℕ))
    (T : Time) (i : ZMod L) : Set (SiteCounts L) :=
  {c | total c ∈ D ∧ (∀ k ∈ s, anchor c k = v k) ∧ j < total c T ∧ anchor c j = i}

lemma trial_meas (j : ℕ) (s : Finset ℕ) (v : ℕ → ZMod L) (hd : MeasurableSet D) :
    MeasurableSet (trial j s v D) := by
  simp only [trial, ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact ((total_meas L).comp (measurable_fst (β := Time))) hd
  case refine_3 => exact prior_meas L (measurableSet_singleton j)
  refine test_forall fun k : ℕ => test_imp (test_const (k ∈ s)) ?_
  exact (show Measurable (fun p : SiteCounts L × Time => anchor (past p.1 p.2) k) from
    ((anchor_meas L).comp (past_meas L)).eval) (measurableSet_singleton (v k))

lemma selected_meas (j : ℕ) (s : Finset ℕ) (v : ℕ → ZMod L) (hd : MeasurableSet D)
    (T : Time) (i : ZMod L) : MeasurableSet (selected j s v D T i) := by
  simp only [selected, ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact total_meas L hd
  case refine_3 => exact measurableSet_lt measurable_const (total_meas L).eval
  case refine_4 => exact (anchor_meas L).eval (measurableSet_singleton i)
  exact test_forall fun k : ℕ => test_imp (test_const (k ∈ s))
    ((anchor_meas L).eval (measurableSet_singleton (v k)))

lemma trial_plant (j : ℕ) (s : Finset ℕ) (v : ℕ → ZMod L) (D : Set (Time → ℕ))
    (i i' : ZMod L) (u : Time) (c : SiteCounts L) :
    (plant i u c,u) ∈ trial j s v D ↔ (plant i' u c,u) ∈ trial j s v D := by
  simp only [trial,mem_ofPred_eq,total_plant,past_plant,prior_plant]

lemma trial_iff (hn : regular n) (hf : ring n i.val u) (hs : ∀ k ∈ s, k < j)
    (v : ℕ → ZMod L) (D : Set (Time → ℕ)) :
    (sites L n,u) ∈ trial j s v D ↔
      total (sites L n) ∈ D ∧ (∀ k ∈ s, anchor (sites L n) k = v k) ∧
        prior (sites L n) u = j := by
  have eq (e : prior (sites L n) u = j) (k : ℕ) (hk : k ∈ s) :=
    past_anchor (i:=i) hn hf ((hs k hk).trans_eq e.symm)
  exact ⟨fun ⟨hd,h,e⟩ => ⟨hd, fun k hk => (eq e k hk).symm.trans (h k hk), e⟩,
    fun ⟨hd,h,e⟩ => ⟨hd,fun k hk => (eq e k hk).trans (h k hk),e⟩⟩

end TetrominoDeposition.Ring
