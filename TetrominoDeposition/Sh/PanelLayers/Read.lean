/-
Le Chen. Square IV.3 and V.3. Jointly priced paths on every common layer. Book, Chapter 20.
Adapted from Sh.Anchor.Reader and Shells.Diameter.{SeeMaximum,WideProbe,SeeWide}.
-/
module

public import TetrominoDeposition.Sh.AnchorPanelTarget
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Shells.Diameter.SeeWide
public import TetrominoDeposition.Cell.FailureSections

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.PanelLayers

open Graphical Shells
open Shells.Diameter (Script Probe readSet readHistory readSet_meas readHistory_valid
  readHistory_iff read_start read_finish read_site probe probe_pair probe_read probe_isLayer
  slab slab_on)

variable {m : ℕ}

namespace Reader

abbrev Input (m : ℕ) := (Fin m → ℝ) × Counts

/-- Keep the index even if two offers have the same ordered pair of sites. -/
abbrev Entry (m : ℕ) := Fin m × Script

def hist (n : Counts) (a T : ℝ) (i : Entry m) :=
  readHistory (before a) (after (a+T)) i.2 (Anchor.axis n)

def eligible (n : Counts) (a T : ℝ) (ends : Fin m → ℤ × ℤ) (i : Entry m) :=
  Anchor.axis n ∈ readSet (before a) (after (a+T)) i.2 ∧
    ((hist n a T i).start,(hist n a T i).finish) = ends i.1

def value (r : Fin m → ℝ) (i : Entry m) : ℝ := r i.1 + i.2.2.length

/-- The witness j must itself be eligible and attain the maximum. -/
def close (n : Counts) (a T b : ℝ) (ends : Fin m → ℤ × ℤ) (r : Fin m → ℝ) (i : Entry m) :=
  eligible n a T ends i ∧ ∃ j, eligible n a T ends j ∧
    (∀ k, eligible n a T ends k → value r k ≤ value r j) ∧ value r j - value r i ≤ b

def event (a T b w : ℝ) (ends : Fin m → ℤ × ℤ) : Set (Input m) :=
  {z | ∃ i j, close z.2 a T b ends z.1 i ∧ close z.2 a T b ends z.1 j ∧
    ∃ k : Probe, let c := probe (before a) (after (a+T)) k (Anchor.axis z.2)
    c ∈ Icc (before a) (after (a+T)) ∧
      w < |((hist z.2 a T i).site c : ℝ) - (hist z.2 a T j).site c|}

lemma event_meas (a T b w : ℝ) (ends : Fin m → ℤ × ℤ) :
    MeasurableSet (event a T b w ends) := by
  have hx : Measurable (fun z : Input m => Anchor.axis z.2) := Anchor.axis_meas.comp measurable_snd
  have he (i : Entry m) : MeasurableSet {z : Input m | eligible z.2 a T ends i} := by
    refine (hx (readSet_meas _ _ _)).inter (measurableSet_eq_fun ?_ measurable_const)
    exact ((read_start _ _ i.2).prodMk (read_finish _ _ i.2)).comp hx
  have hv (i : Entry m) : Measurable (fun z : Input m => value z.1 i) :=
    (measurable_pi_apply i.1 |>.comp measurable_fst).add measurable_const
  have hc (i : Entry m) : MeasurableSet {z : Input m | close z.2 a T b ends z.1 i} :=
    (he i).inter (test_exists fun j => (he j).inter
      ((test_forall fun k => test_imp (he k) (measurableSet_le (hv k) (hv j))).inter
        (measurableSet_le ((hv j).sub (hv i)) measurable_const)))
  refine test_exists fun i => test_exists fun j =>
    (hc i).inter ((hc j).inter (test_exists fun k => ?_))
  have h := probe_read (before a) (after (a+T)) k
  have hd := measurable_of_countable (fun x : ℤ × ℤ => |(x.1 : ℝ) - x.2|)
  refine (hx (h.inside _ _)).inter (measurableSet_lt (measurable_const (a := w)) ?_)
  exact hd.comp (((read_site _ _ i.2 h).prodMk (read_site _ _ j.2 h)).comp hx)

variable {n : Counts} {a T b : ℝ} {ends : Fin m → ℤ × ℤ} {r : Fin m → ℝ} {p : History}

lemma eligible_slab (hn : good n) {i : Entry m} (hi : eligible n a T ends i) :
    slab a T (Anchor.axis n) (hist n a T i) :=
  readHistory_valid (Anchor.axis_regular hn.1) hi.1

lemma sound (hn : good n) {i : Entry m} (hi : eligible n a T ends i) :
    AnchorPanel.Priced n a T ends r (hist n a T i) (value r i) :=
  ⟨eligible_slab hn hi,i.1,hi.2,by simp [value,Anchor.pay,hist,readHistory]⟩

lemma complete (hn : good n) {x : ℝ} (hp : AnchorPanel.Priced n a T ends r p x) :
    ∃ i, eligible n a T ends i ∧ hist n a T i = p ∧ value r i = x := by
  obtain ⟨hp,j,hj,rfl⟩ := hp
  obtain ⟨s,hs,rfl⟩ := (readHistory_iff (Anchor.axis_regular hn.1)).mp hp
  exact ⟨(j,s),⟨hs,hj⟩,rfl,by simp [value,Anchor.pay,readHistory]⟩

lemma near_iff (hn : good n) : AnchorPanel.Near n a T ends r b p ↔
    ∃ i, close n a T b ends r i ∧ hist n a T i = p := by
  constructor
  · rintro ⟨x,M,hp,hM,hb⟩
    obtain ⟨i,hi,rfl,rfl⟩ := complete hn hp
    obtain ⟨q,hq⟩ := hM.1
    obtain ⟨j,hj,_,rfl⟩ := complete hn hq
    exact ⟨i,⟨hi,j,hj,fun _ hk => hM.2 ⟨_,sound hn hk⟩,hb⟩,rfl⟩
  · rintro ⟨i,⟨hi,j,hj,hmax,hb⟩,rfl⟩
    refine ⟨_,_,sound hn hi,⟨⟨_,sound hn hj⟩,?_⟩,hb⟩
    rintro y ⟨q,hq⟩
    obtain ⟨k,hk,_,rfl⟩ := complete hn hq
    exact hmax k hk

lemma event_iff (hn : good n) {w : ℝ} :
    (r,n) ∈ event a T b w ends ↔ AnchorPanel.Wide n a T b w ends r := by
  constructor
  · rintro ⟨i,j,hi,hj,k,hk,hw⟩
    have hl := probe_isLayer (a := before a) (b := after (a+T))
      (.inl rfl) (.inr (.inl rfl)) k (Anchor.axis n)
    exact ⟨_,_,_,(near_iff hn).mpr ⟨i,hi,rfl⟩,(near_iff hn).mpr ⟨j,hj,rfl⟩,
      (slab_on (eligible_slab hn hi.1)).mpr ⟨hl,hk⟩,
      (slab_on (eligible_slab hn hj.1)).mpr ⟨hl,hk⟩,hw⟩
  · rintro ⟨p,q,c,hp,hq,hc,_,hw⟩
    obtain ⟨i,hi,rfl⟩ := (near_iff hn).mp hp
    obtain ⟨j,hj,rfl⟩ := (near_iff hn).mp hq
    have h₁ := eligible_slab hn hi.1
    have h₂ := eligible_slab hn hj.1
    have hd := (slab_on h₁).mp hc
    obtain ⟨k,_,hl,hr,he,hf⟩ := probe_pair (Anchor.axis_regular hn.1)
      h₁.1 h₂.1 (.inl rfl) hd.2.1 (after (a+T))
    exact ⟨i,j,hi,hj,k,⟨hl,hr.trans hd.2.2⟩,by rwa [he,hf]⟩

end Reader

/-- A single measurable event works for every price vector and every good record. -/
lemma read_wide (a T b w : ℝ) (ends : Fin m → ℤ × ℤ) :
    ∃ E : Set ((Fin m → ℝ) × Counts), MeasurableSet E ∧
      ∀ n, good n → ∀ r, (r,n) ∈ E ↔ AnchorPanel.Wide n a T b w ends r :=
  ⟨Reader.event a T b w ends,Reader.event_meas a T b w ends,fun _ hn _ => Reader.event_iff hn⟩

/-- The entire price vector is independent of the clocks. Its coordinates
can have an arbitrary joint distribution. -/
lemma random_prices {E : Set ((Fin m → ℝ) × Counts)} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {δ : ℝ}
    (hE : MeasurableSet E) (hN : Measurable N) (h : ∀ r, P.real {ω | (r,N ω) ∈ E} ≤ δ) :
    ∀ ν : Measure (Fin m → ℝ), IsProbabilityMeasure ν →
      (ν.prod P).real {x | (x.1,N x.2) ∈ E} ≤ δ := by
  intro ν hν
  have hm : Measurable (fun x : (Fin m → ℝ) × Ω => (x.1,N x.2)) :=
    measurable_fst.prodMk (hN.comp measurable_snd)
  exact Cell.Chord.section_cost (hm hE).nullMeasurableSet
    (measureReal_nonneg.trans (h 0)) (Eventually.of_forall h)

end TetrominoDeposition.Sh.PanelLayers
