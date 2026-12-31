/-
Le Chen. Read simultaneous connections from the local marked increments. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConfinedLaw.ReadSteps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Confined

open Graphical Lift

/-- The set of visited sites is determined by the list of offsets.
There is no union over arbitrary subsets of the line. -/
def connections (I J : Set ℤ) (h : ℝ) (s t : Time) : Set Data :=
  {D | ∀ x ∈ I, ∀ y ∈ I, ∃ (q : ℤ) (cs : List ℤ),
    seen x (visits x cs) ⊆ J ∧ h ≤ (q : ℝ) ∧ readSteps D s t y cs x (Ioc s t) q}

lemma connections_meas (I J : Set ℤ) (h : ℝ) (s t : Time) :
    MeasurableSet (connections I J h s t) := by
  unfold connections
  exact test_forall fun x => test_imp (test_const _) (test_forall fun y =>
    test_imp (test_const _) (test_exists fun q => test_exists fun cs =>
      (test_const _).inter ((test_const _).inter
        (readSteps_meas cs (readable.initial s t) x y q))))

lemma connections_iff (I J : Set ℤ) (h : ℝ) (s t : Time)
    (n : Counts) (b : Cell.Bits) (hn : regular n) :
    localData J s t id n b ∈ connections I J h s t ↔
      joins I J h (traceLine n b s (Ioc s t)) := by
  constructor
  · intro hc x hx y hy
    obtain ⟨q,cs,hv,hq,hr⟩ := hc x hx y hy
    exact ⟨q,_,hv,hq,cs,(readSteps_iff hn (Subset.refl _) hv).mp hr,rfl⟩
  · intro hc x hx y hy
    obtain ⟨q,_,hv,hq,cs,hr,rfl⟩ := hc x hx y hy
    exact ⟨q,cs,hv,hq,(readSteps_iff hn (Subset.refl _) hv).mpr hr⟩

end TetrominoDeposition.Ring.Confined
