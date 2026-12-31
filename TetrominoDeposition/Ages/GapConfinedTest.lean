/-
Le Chen. Measurable test for the existence of a rewarded confined route. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapConfinedRoute

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace Confined

def event (T : Time) (W b d r : ℝ) (pos : Bool) : Set ClockField :=
  {F | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧ (if pos then y ≤ x else x ≤ y) ∧
    ∃ (cs : List ℤ) (k : ℤ), word F T cs y (Ioc 0 T) x k ∧
      confined W cs y ∧ b ≤ d*k-r}

def shifted (n : Counts) (B : Bits) (a T : Time) (W b d r : ℝ) (pos : Bool) (z : ℤ) :=
  ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧ (if pos then y ≤ x else x ≤ y) ∧
    ∃ (cs : List ℤ) (k : ℤ), Route n (marks B) (a+0) (y+z) (Ioc (a+0) (a+T)) cs (x+z) k ∧
      confined W cs y ∧ b ≤ d*k-r

lemma event_meas (T : Time) (W b d r : ℝ) (pos : Bool) :
    MeasurableSet (event T W b d r pos) := by
  unfold event
  refine test_exists fun x => test_exists fun y => both (test_const _)
    (both (test_const _) (both (test_const _) (test_exists fun cs =>
      test_exists fun k => both ?_ (test_const _))))
  exact word_meas T cs x y k (fun _ => Ioc 0 T) fun i p => arrive_meas T i p measurableSet_Ioc

lemma Tracks.event_iff {F : ClockField} {n : Counts} {B : Bits} {a T : Time}
    {W : ℝ} {z : ℤ} (h : Tracks F n B a T z W) (hn : regular n) (b d r : ℝ) (pos : Bool) :
    F ∈ event T W b d r pos ↔ shifted n B a T W b d r pos z := by
  constructor
  · rintro ⟨x,y,hx,hy,hs,cs,k,hw,hc,hq⟩
    exact ⟨x,y,hx,hy,hs,cs,k,(word_iff hn h hc Subset.rfl
      (moved_closed a 0 T)).mp hw,hc,hq⟩
  · rintro ⟨x,y,hx,hy,hs,cs,k,hw,hc,hq⟩
    exact ⟨x,y,hx,hy,hs,cs,k,(word_iff hn h hc Subset.rfl
      (moved_closed a 0 T)).mpr hw,hc,hq⟩

end Confined

end TetrominoDeposition.Ages.Diagram
