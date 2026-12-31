/-
Le Chen. T:sh-order, I13e–g. D3. A single change for a list of insertions. Determine the
effective proposals on the shared sites, then reject the whole change if one of those
proposals meets an exterior launch. Book, Chapter 20. Adapts Sh.AnchorCrossings.Compose.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.ComposeClip
public import TetrominoDeposition.Sh.UprightCrossings.ComposeSteps
import TetrominoDeposition.Shells.Selected.TraceQuiet

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Function
open scoped Classical

namespace TetrominoDeposition.Sh.Upright.Crossing.Compose

open Shells
open Cell (Tag)
open Shells.Diameter (Region)
open Shells.Lines (Clock Change Adds Agree)

variable {I V : Type} {Q : Region} {R : I → Region} {U : I → Clock → V → Points}
  {f : I → Clock → V → Clock} {s : List I} {X Y : Clock} {x : I → V}

def points (Q : Region) (f : I → Clock → V → Clock) (s : List I)
    (X : Clock) (x : I → V) : Points :=
  actual f s (clip Q X) x

/-- The run on the shared sites and the run on the full clock make the same additions. -/
def Safe (Q : Region) (f : I → Clock → V → Clock) (s : List I) (X : Clock) (x : I → V) : Prop :=
  actual f s X x = points Q f s X x

def act (Q : Region) (f : I → Clock → V → Clock) (s : List I) (X : Clock) (x : I → V) : Clock :=
  if Safe Q f s X x then run f s X x else X

lemma act_of_safe (h : Safe Q f s X x) : act Q f s X x = run f s X x :=
  ite_eq_left h

variable [MeasurableSpace V]

/-- Two clocks sharing the core make the same additions if each avoids the
other's additions. On either side one can instead give success at every step. -/
lemma sync (hc : ∀ i, Change (R i) (U i) (f i))
    (hQ : ∀ i, Q.lo ≤ (R i).lo ∧ (R i).hi ≤ Q.hi ∧ (R i).sites ⊆ Q.sites)
    (he : Agree Q X.1 Y.1)
    (hx : Good U f s X x ∨ ∀ p ∈ actual f s Y x, ∀ z, ¬ Launch X.1 p.1 z)
    (hy : Good U f s Y x ∨ ∀ p ∈ actual f s X x, ∀ z, ¬ Launch Y.1 p.1 z) :
    actual f s X x = actual f s Y x := by
  induction s generalizing X Y with
  | nil => simp [actual,extra,run]
  | cons i l ih =>
    have ha := (hc i).reads X Y (fun t ht z hz =>
      he t ⟨(hQ i).1.trans ht.1, ht.2.trans (hQ i).2.1⟩ z ((hQ i).2.2 hz)) (x i)
    rw [actual_cons hc] at hx hy
    have e := Set.Subset.antisymm
      (step_compare (hc i) ha.symm (hy.imp And.left fun b p hp => b p (.inl hp)))
      (step_compare (hc i) ha (hx.imp And.left fun b p hp => b p (.inl hp)))
    have ax := step_adds (hc i) X (x i)
    have ay := step_adds (hc i) Y (x i)
    have ax' := ax
    rw [e] at ax'
    have ae := add_agree he ax' ay
    rw [actual_cons hc,actual_cons hc,e]
    congr 1
    apply ih ae
    · refine hx.imp And.right fun b p hp z hz => ?_
      rcases (ax.2 _ _).mp hz with hz|hz
      · exact b p (.inr hp) z hz
      · exact (actual_adds hc l _ _).1 p hp z ((ay.2 _ _).mpr (.inr (e ▸ hz)))
    · refine hy.imp And.right fun b p hp z hz => ?_
      rcases (ay.2 _ _).mp hz with hz|hz
      · exact b p (.inr hp) z hz
      · exact (actual_adds hc l _ _).1 p hp z ((ax.2 _ _).mpr (.inr (e.symm ▸ hz)))

lemma safe_of_good (hc : ∀ i, Change (R i) (U i) (f i))
    (hQ : ∀ i, Q.lo ≤ (R i).lo ∧ (R i).hi ≤ Q.hi ∧ (R i).sites ⊆ Q.sites)
    (hg : Good U f s X x) : Safe Q f s X x :=
  sync hc hQ (agree_clip Q X) (.inl hg) (.inr fun p hp z hz =>
    (actual_adds hc _ _ _).1 p hp z ((clip_launch _ _ _ _).mp hz).2)

lemma adds_of_safe (hc : ∀ i, Change (R i) (U i) (f i)) (h : Safe Q f s X x) :
    Adds (points Q f s X x) X (act Q f s X x) := by
  rw [act_of_safe h,← show actual f s X x = _ from h]
  exact actual_adds hc s X x

lemma safe_local (hc : ∀ i, Change (R i) (U i) (f i))
    (hQ : ∀ i, Q.lo ≤ (R i).lo ∧ (R i).hi ≤ Q.hi ∧ (R i).sites ⊆ Q.sites)
    (s : List I) (hxy : Agree (Region.mk Q.lo Q.hi univ) X.1 Y.1) (x : I → V) :
    Safe Q f s X x ↔ Safe Q f s Y x := by
  have he : Agree Q X.1 Y.1 := fun t ht z _ => hxy t ht z trivial
  unfold Safe points
  rw [actual_local hc hQ s hxy x,actual_local hc hQ s (clip_agree he) x]

/-- Clipping after the run retains exactly the new points. -/
lemma clip_actual (hc : ∀ i, Change (R i) (U i) (f i))
    (hQ : ∀ i, Q.lo ≤ (R i).lo ∧ (R i).hi ≤ Q.hi ∧ (R i).sites ⊆ Q.sites)
    (s : List I) (X : Clock) (x : I → V) :
    Adds (actual f s X x) (clip Q X) (clip Q (run f s X x)) := by
  have ha := actual_adds hc s X x
  refine ⟨fun p hp z hz => ha.1 p hp z ((clip_launch _ _ _ _).mp hz).2,fun t z => ?_⟩
  rw [clip_launch,clip_launch,ha.2,and_or_left]
  exact or_congr Iff.rfl (and_iff_right_of_imp fun hu => (actual_inside hc hQ hu).2)

lemma safe_iff (hc : ∀ i, Change (R i) (U i) (f i))
    (hQ : ∀ i, Q.lo ≤ (R i).lo ∧ (R i).hi ≤ Q.hi ∧ (R i).sites ⊆ Q.sites)
    (s : List I) (X : Clock) (x : I → V) :
    Safe Q f s X x ↔ clip Q (run f s X x) = run f s (clip Q X) x := by
  have hx := clip_actual hc hQ s X x
  have hy := actual_adds hc s (clip Q X) x
  unfold Safe points
  constructor
  · intro he
    exact Subtype.ext (Lines.launch_ext (Subtype.property _) (Subtype.property _)
      fun t z => by rw [hx.2,hy.2,he])
  · intro he
    rw [← extra_eq hx,← extra_eq hy,he]

theorem safe_meas (hc : ∀ i, Change (R i) (U i) (f i))
    (hQ : ∀ i, Q.lo ≤ (R i).lo ∧ (R i).hi ≤ Q.hi ∧ (R i).sites ⊆ Q.sites) (s : List I) :
    MeasurableSet {w : Clock × (I → V) | Safe Q f s w.1 w.2} := by
  simp only [safe_iff hc hQ]
  have hm := run_meas (fun i => (hc i).meas) s
  exact same_meas ((clip_meas Q).comp hm)
    (hm.comp (((clip_meas Q).comp measurable_fst).prodMk measurable_snd))

theorem change (hc : ∀ i, Change (R i) (U i) (f i))
    (hQ : ∀ i, Q.lo ≤ (R i).lo ∧ (R i).hi ≤ Q.hi ∧ (R i).sites ⊆ Q.sites) (s : List I) :
    Change Q (points Q f s) (act Q f s) where
  meas := Measurable.ite (safe_meas hc hQ s) (run_meas (fun i => (hc i).meas) s) measurable_fst
  reads _ _ h x := actual_local hc hQ s (clip_agree h) x
  inside X x := ⟨actual_finite hc s (clip Q X) x,fun _ hp => actual_inside hc hQ hp⟩
  distinct X x p hp q hq h := by
    have hq' : Launch (run f s (clip Q X) x).1 p.1 q.2 := h.symm ▸ hq.1
    exact Prod.ext h (Selected.launch_unique (run f s (clip Q X) x).2 hp.1 hq')
  adds X x h := adds_of_safe hc (sync hc hQ (agree_clip Q X) (.inr h) (.inr fun p hp z hz =>
    (actual_adds hc s X x).1 p hp z ((clip_launch _ _ _ _).mp hz).2))
  stays X x h := by
    obtain ⟨p,hp,z,hz⟩ := h
    exact ite_eq_right fun hs => (adds_of_safe hc hs).1 p hp z hz

theorem marked (hc : ∀ i, Change (R i) (U i) (f i))
    (hm : ∀ i X v u, u ∈ U i X v → u.2.2 = true) (Q : Region) (s : List I) :
    ∀ X x u, u ∈ points Q f s X x → u.2.2 = true := by
  intro X x u hu
  obtain ⟨i,W,hi⟩ := actual_source hc hu
  exact hm i W _ u hi

theorem of_good (hc : ∀ i, Change (R i) (U i) (f i))
    (hQ : ∀ i, Q.lo ≤ (R i).lo ∧ (R i).hi ≤ Q.hi ∧ (R i).sites ⊆ Q.sites)
    (hs : s.Pairwise (fun i j => (R i).apart (R j))) (hg : Good U f s X x) :
    points Q f s X x = {u | ∃ i ∈ s, u ∈ U i X (x i)} ∧ act Q f s X x = run f s X x ∧
      Adds (points Q f s X x) X (act Q f s X x) := by
  have h := safe_of_good hc hQ hg
  exact ⟨Eq.trans (Eq.symm h) (extra_eq (good_adds hc hs hg)),act_of_safe h,adds_of_safe hc h⟩

end TetrominoDeposition.Sh.Upright.Crossing.Compose
