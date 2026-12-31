/-
Le Chen. A local test of the endpoints, offsets and reward of an ordinary path. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Target
public import TetrominoDeposition.Ring.ConfinedLaw.ReadSteps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Confined Lift

/-- The offsets determine all visited sites. The test needs no quantifier
over arbitrary sets of sites. -/
def routeTest (J : Set ℤ) (s t : Time) (F : ℤ → ℤ → ℤ → List ℤ → Prop) : Set Data :=
  {D | ∃ (x y q : ℤ) (cs : List ℤ), seen x (visits x cs) ⊆ J ∧
    readSteps D s t y cs x (Ioc s t) q ∧ F x y q cs}

lemma routeTest_meas (J : Set ℤ) (s t : Time) (F : ℤ → ℤ → ℤ → List ℤ → Prop) :
    MeasurableSet (routeTest J s t F) := by
  unfold routeTest
  exact test_exists fun x => test_exists fun y => test_exists fun q => test_exists fun cs =>
    (test_const _).inter ((readSteps_meas cs (readable.initial s t) x y q).inter (test_const _))

lemma routeTest_iff (J : Set ℤ) (s t : Time) (F : ℤ → ℤ → ℤ → List ℤ → Prop)
    (n : Counts) (m : Cell.Bits) (hn : regular n) :
    localData J s t id n m ∈ routeTest J s t F ↔
      ∃ (x y q : ℤ) (cs : List ℤ), seen x (visits x cs) ⊆ J ∧
        Route n (Cell.marks m) s x (Ioc s t) cs y q ∧ F x y q cs := by
  constructor
  · rintro ⟨x,y,q,cs,hv,hr,hf⟩
    exact ⟨x,y,q,cs,hv,(readSteps_iff hn (Subset.refl _) hv).mp hr,hf⟩
  · rintro ⟨x,y,q,cs,hv,hr,hf⟩
    exact ⟨x,y,q,cs,hv,(readSteps_iff hn (Subset.refl _) hv).mpr hr,hf⟩

end TetrominoDeposition.Ring.Box
