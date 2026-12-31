/- Le Chen. V.1. An extreme square path on the positive half of an axis. Book, Chapters 16
and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.MeetingsTarget
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Insert
public import TetrominoDeposition.Shells.Selected.FreshLimit

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure

open Graphical (Time Counts Clocks)
open Shells Shells.Diameter Shells.Selected
open Cell (AxisZ Tag RecordZ stored)
open Anchor (Sources fromList pay)
open SlabCost (cost)
universe u

variable {m n : ℕ} {T a t L v W H : ℝ} {A : Sources} {right : Bool}
  {X : AxisZ} {p q : History}

def wins (T : ℝ) (A : Sources) (X : AxisZ) (p : History) : Prop :=
  slab 0 T X p ∧ ∃ s, fromList A p s ∧
    IsGreatest {v | ∃ q, slab 0 T X q ∧ fromList A q v} s

def picked (T : ℝ) (A : Sources) (right : Bool) (X : AxisZ) (p : History) : Prop :=
  wins T A X p ∧ ∀ q, wins T A X q → ∀ c, p.On none c → LeadsAt right p q c

lemma same_sites (hp : picked T A right X p) (hq : picked T A right X q)
    (c : Layer) (hc : p.On none c) : p.site c = q.site c := by
  have h := hp.2 q hq.1 c hc
  have k := hq.2 p hp.1 c ((slab_on hq.1.1).mpr ((slab_on hp.1.1).mp hc))
  cases right <;> simp only [LeadsAt, Bool.false_eq_true, ite_false, ite_true] at h k
  · exact le_antisymm h k
  · exact le_antisymm k h

/-- Ordinary valid paths are unchanged. A square script earns its length. -/
lemma script {a b : Layer} {E : AxisZ → History → Prop}
    (h : ∀ p, Diameter.Observed id p → Measurable (fun X => pay (p X)) →
      Visible id (fun X => E X (p X))) :
    Visible id (fun X => ∃ p : History, p.Across X none a b ∧ E X p) := by
  have hv : Visible id (fun X => ∃ i : Script, X ∈ readSet a b i ∧ E X (readHistory a b i X)) := by
    refine Visible.ex fun i => (Visible.of_meas (readSet_meas a b i)).and (h _ ?_ ?_)
    · exact ⟨read_start a b i,read_finish a b i,
        (measurable_of_countable (fun k : ℤ => (k:ℝ))).comp (read_reward a b i),
        fun _ hu => read_site a b i hu⟩
    · simp only [pay,readHistory,List.length_map]
      exact measurable_const
  refine hv.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨_,readHistory_valid hX hi,he⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨i,hi,he⟩

lemma inspect_score {E : AxisZ → History → ℝ → Prop}
    (h : ∀ p s, Diameter.Observed id p → Measurable s → Visible id (fun X => E X (p X) (s X))) :
    Visible id (fun X => ∃ p s, slab 0 T X p ∧ fromList A p s ∧ E X p s) := by
  have hv : Visible id (fun X => ∃ p, slab 0 T X p ∧ ∃ i,
      p.start = A.site i ∧ E X p (A.offer i + pay p)) := by
    refine script fun p hp hu => Visible.ex fun i =>
      (Visible.of_meas (measurableSet_eq_fun hp.start measurable_const)).and
        (h p _ hp (hu.const_add _))
  refine hv.congr fun _ _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,i,hi,he⟩
    exact ⟨p,_,hp,⟨i,hi,rfl⟩,he⟩
  · rintro ⟨p,s,hp,⟨i,hi,rfl⟩,he⟩
    exact ⟨p,hp,i,hi,he⟩

lemma inspect_pick {E : AxisZ → History → Prop}
    (h : ∀ p, Diameter.Observed id p → Visible id (fun X => E X (p X))) :
    Visible id (fun X => ∃ p, picked T A right X p ∧ E X p) := by
  have H : Visible id (fun X => ∃ p s, slab 0 T X p ∧ fromList A p s ∧
      (¬ ∃ q w, slab 0 T X q ∧ fromList A q w ∧
        ¬ (w ≤ s ∧ (w = s → ¬ Fall right T X p q))) ∧ E X p) := by
    refine inspect_score fun p s hp hs => Visible.and (Visible.neg ?_) (h p hp)
    refine inspect_score fun q w hq hw => Visible.neg (Visible.and
      (Visible.of_meas (measurableSet_le hw hs)) ?_)
    exact (Visible.of_meas (measurableSet_eq_fun hw hs)).imp (inspect_fall hp hq).neg
  refine H.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨p,s,hp,hl,hn,he⟩
    have hq : ∀ q w, slab 0 T X q → fromList A q w →
        w ≤ s ∧ (w = s → ¬ Fall right T X p q) := by
      intro q w hq hw
      exact Classical.byContradiction fun h' => hn ⟨q,w,hq,hw,h'⟩
    have hm : IsGreatest {v | ∃ q, slab 0 T X q ∧ fromList A q v} s :=
      ⟨⟨p,hp,hl⟩,by rintro w ⟨q,hg,hk⟩; exact (hq q w hg hk).1⟩
    refine ⟨p,⟨⟨hp,s,hl,hm⟩,?_⟩,he⟩
    rintro q ⟨hg,w,hk,hw⟩
    exact (fall_iff hX hp hg).mp ((hq q w hg hk).2 (hw.unique hm))
  · rintro ⟨p,⟨⟨hp,s,hl,hm⟩,hg⟩,he⟩
    refine ⟨p,s,hp,hl,?_,he⟩
    rintro ⟨q,w,hq,hw,hn⟩
    apply hn
    refine ⟨hm.2 ⟨q,hq,hw⟩,?_⟩
    rintro rfl
    exact (fall_iff hX hp hq).mpr (hg q ⟨hq,_,hw,hm⟩)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Exposure
