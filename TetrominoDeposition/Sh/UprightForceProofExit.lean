/-
Le Chen. T:sh-order, I10f. The event of a cheap path visiting an exterior site is
increasing. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofFollow
public import TetrominoDeposition.Sh.UprightLocalProofRead
public import TetrominoDeposition.Sh.UprightRepeatProofSampling
public import TetrominoDeposition.Sh.UprightForceTarget
public import TetrominoDeposition.Shells.CuttingPlanarity.JoinSites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Anchor (Span axis)
open Graphical (test_exists test_imp test_forall)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid
  read_start read_site probe probe_read)
open CuttingPlanarity (cutting site_initial join_left)

variable {v h : ℝ} {a b : Layer} {I J : Set ℤ} {n m : Counts}

def escape (v h : ℝ) (a b : Layer) (I J : Set ℤ) : Set Counts :=
  axis ⁻¹' {X | ∃ k : Script, X ∈ readSet a b k ∧ (readHistory a b k X).start ∈ I ∧
    cost v (readHistory a b k X) ≤ h ∧
    ¬ ∀ j, probe a b j X ∈ Icc a b → (readHistory a b k X).site (probe a b j X) ∈ J}

lemma escape_meas (v h : ℝ) (a b : Layer) (I J : Set ℤ) :
    MeasurableSet (escape v h a b I J) := by
  apply MeasurableSet.preimage _ Anchor.axis_meas
  refine test_exists fun k => (readSet_meas a b k).inter
    (((to_countable I).measurableSet.preimage (read_start a b k)).inter
    ((measurableSet_le (LocalBox.cost_read v a b k) measurable_const).inter
      (MeasurableSet.compl (test_forall fun j => ?_))))
  have hp := probe_read a b j
  exact test_imp (hp.inside _ _) ((to_countable J).measurableSet.preimage (read_site a b k hp))

lemma escape_iff (hn : regular n) :
    n ∈ escape v h a b I J ↔
      ∃ p, path n a b p ∧ p.start ∈ I ∧ cost v p ≤ h ∧ ¬ p.Confined none J := by
  have hX := Anchor.axis_regular hn
  constructor
  · rintro ⟨k,hk,hs,hc,ho⟩
    have hp := readHistory_valid hX hk
    exact ⟨_,hp,hs,hc,fun hJ => ho ((Interior.cyl_confines_iff hX hp).mp hJ)⟩
  · rintro ⟨p,hp,hs,hc,ho⟩
    obtain ⟨k,hk,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨k,hk,hs,hc,fun hJ => ho ((Interior.cyl_confines_iff hX hp).mpr hJ)⟩

/-- Preserve an exterior visit by replaying on either side of its layer.
This keeps the intermediate site even if new rings there pay for stays. -/
lemma escape_grows (hab : Span a b) (hh : adds n m) (he : n ∈ escape v h a b I J) :
    m ∈ escape v h a b I J := by
  obtain ⟨p,hp,hi,hc,hout⟩ := (escape_iff hh.1).mp he
  unfold History.Confined at hout
  push Not at hout
  obtain ⟨c,hc',hj⟩ := hout
  have hc₁ := cutting (axis n)
  have hc₂ := cutting (axis m)
  have h₁ := cut_endpoints hc₁ hp.1 (on_first hp.1) hc' hc'.2.1
  have h₂ := cut_endpoints hc₁ hp.1 hc' (on_last hp.1) hc'.2.2
  have ha : Span p.first c := ⟨hp.1.1,hc'.1,hc'.2.1,
    hc'.2.2.trans (hp.2.2.trans_le hab.2.2.2)⟩
  have hb : Span c p.last := ⟨hc'.1,hp.1.2.1,hc'.2.2,hp.2.2.trans_le hab.2.2.2⟩
  obtain ⟨l,hl,hl₁,hl₂,_,hlp⟩ := LocalBox.persist hh ha h₁.1
    (J := univ) (fun _ _ => mem_univ _) v
  obtain ⟨r,hr,hr₁,hr₂,_,hrp⟩ := LocalBox.persist hh hb h₂.1
    (J := univ) (fun _ _ => mem_univ _) v
  have hleft : Endpoints (axis m) none p.first c p.start (p.site c) l :=
    ⟨hl,(hl₁.trans h₁.2.1).trans (site_initial hp.1),hl₂.trans h₁.2.2⟩
  have hright : Endpoints (axis m) none c p.last (p.site c) p.finish r :=
    ⟨hr,hr₁.trans h₂.2.1,hr₂.trans h₂.2.2⟩
  have hf := join_endpoints hc₂ hleft hright
  have hmid := hl.2.2.trans hr.2.1.symm
  refine (escape_iff hh.2.1).mpr ⟨l.join r,
    ⟨hf.1.1,hf.1.2.1.trans hp.2.1,hf.1.2.2.trans hp.2.2⟩,hf.2.1.symm ▸ hi,?_,?_⟩
  · rw [Ordinary.joined Repetition.additive v hmid]
    rw [Ordinary.split_cost Repetition.additive hc₁ hp.1 hc' v] at hc
    exact (add_le_add hlp hrp).trans hc
  · intro hJ
    have hv := hJ c ⟨hc'.1,hf.1.2.1.trans_le hc'.2.1,hc'.2.2.trans_eq hf.1.2.2.symm⟩
    rw [join_left hl.1 hr.1 hmid hl.2.2.ge,← hl.2.2] at hv
    exact hj (hleft.2.2 ▸ hv)

end TetrominoDeposition.Sh.Upright.Forcing
