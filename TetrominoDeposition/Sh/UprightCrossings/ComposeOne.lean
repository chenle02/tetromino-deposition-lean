/-
Le Chen. T:sh-order, I13e–g. D3. A measurable test on the whole strip for one change. An
invisible proposal colliding inside its own sites can be replaced by the empty proposal
without changing the action. Book, Chapter 20. Adapts Sh.AnchorCrossings.ComposeOne.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Compose

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Function
open scoped Classical

namespace TetrominoDeposition.Sh.Upright.Crossing.Compose

open Shells
open Shells.Diameter (Region)
open Shells.Lines (Clock Change Adds Agree)

variable {V : Type} {R : Region} {U : Clock → V → Points}
  {f : Clock → V → Clock} {X Y : Clock} {x : V}

def onePoints (R : Region) (f : Clock → V → Clock) (X : Clock) (x : V) : Points :=
  extra (clip R X) (f (clip R X) x)

def oneSafe (R : Region) (f : Clock → V → Clock) (X : Clock) (x : V) : Prop :=
  extra X (f X x) = onePoints R f X x

variable [MeasurableSpace V]

private lemma self_inside (R : Region) (_ : Unit) :
    R.lo ≤ R.lo ∧ R.hi ≤ R.hi ∧ R.sites ⊆ R.sites := ⟨le_rfl,le_rfl,Subset.rfl⟩

theorem one_safe_meas (hc : Change R U f) :
    MeasurableSet {w : Clock × V | oneSafe R f w.1 w.2} := by
  have he (X : Clock) (v : V) : oneSafe R f X v ↔ clip R (f X v) = f (clip R X) v :=
    safe_iff (fun _ : Unit => hc) (self_inside R) [()] X (fun _ => v)
  simp only [he]
  exact same_meas ((clip_meas R).comp hc.meas)
    (hc.meas.comp (((clip_meas R).comp measurable_fst).prodMk measurable_snd))

theorem one_safe_local (hc : Change R U f)
    (hxy : Agree (Region.mk R.lo R.hi univ) X.1 Y.1) (x : V) :
    oneSafe R f X x ↔ oneSafe R f Y x :=
  safe_local (fun _ : Unit => hc) (self_inside R) [()] hxy (fun _ => x)

theorem one_safe_of_adds (hc : Change R U f) (ha : Adds (U X x) X (f X x)) :
    oneSafe R f X x :=
  safe_of_good (fun _ : Unit => hc) (self_inside R) (s := [()]) (X := X) (x := fun _ => x)
    ⟨ha,trivial⟩

theorem one_adds_of_safe (hc : Change R U f) (hs : oneSafe R f X x) :
    Adds (onePoints R f X x) X (f X x) := by
  rw [← show extra X (f X x) = _ from hs]
  exact step_adds hc _ _

theorem one_points_of_adds (hc : Change R U f) (ha : Adds (U X x) X (f X x)) :
    onePoints R f X x = U X x :=
  Eq.trans (Eq.symm (one_safe_of_adds hc ha)) (extra_eq ha)

theorem one_marked (hc : Change R U f) (hm : ∀ X x u, u ∈ U X x → u.2.2 = true) :
    ∀ X x u, u ∈ onePoints R f X x → u.2.2 = true :=
  fun X x u hu => hm (clip R X) x u (step_sub hc _ _ hu)

theorem one_change (hc : Change R U f) : Change R (onePoints R f) f := by
  have h := change (fun _ : Unit => hc) (self_inside R) [()]
  refine ⟨hc.meas,fun X Y he x => h.reads X Y he (fun _ => x),
    fun X x => h.inside X (fun _ => x),fun X x => h.distinct X (fun _ => x),?_,?_⟩
  · intro X x hn
    apply one_adds_of_safe hc
    exact sync (fun _ : Unit => hc) (self_inside R) (s := [()]) (x := fun _ => x)
      (agree_clip R X) (.inr hn) (.inr fun p hp z hz =>
        (step_adds hc X x).1 p hp z ((clip_launch _ _ _ _).mp hz).2)
  · rintro X x ⟨p,hp,z,hz⟩
    exact hc.stays X x ⟨p,by
      rw [hc.reads X _ (agree_clip R X)]
      exact step_sub hc _ _ hp,z,hz⟩

end TetrominoDeposition.Sh.Upright.Crossing.Compose
