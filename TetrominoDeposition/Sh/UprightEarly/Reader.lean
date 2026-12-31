/- Le Chen. I12b. An encounter in the same unit bin, adapted from CutMass.Early.Reader. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Probes

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

namespace Pairs

open Diameter


def age (d : Data) (c : Layer) := time c + d.H

def point (d : Data) (r : ℚ) := probe (before ((r : ℝ) - d.H)) (post 0)

def hit (d : Data) (h : ℝ) (ix : Index) (m : Counts) : Prop :=
  ∃ (i : Entry d true) (j : Entry d false) (r : ℚ) (k : Diameter.Probe),
    let c := point d r k (axis m)
    close d true h i m ∧ close d false h j m ∧
    age d c ∈ Ioo 0 (d.H : ℝ) ∧ age d c ∈ Ico (ix.1 : ℝ) ((ix.1 : ℝ)+1) ∧
    (play d i.2 m).site c = ix.2 ∧ |((play d j.2 m).site c : ℝ) - ix.2| ≤ h ∧
    distinct d i.2 j.2 (point d r k) m

lemma hit_meas (d : Data) (h : ℝ) (ix : Index) : MeasurableSet {m | hit d h ix m} := by
  apply test_exists
  intro i
  apply test_exists
  intro j
  apply test_exists
  intro r
  apply test_exists
  intro k
  have hr : LayerRead (point d r k) := probe_read _ _ _
  have ht : Measurable (fun m => age d (point d r k (axis m))) :=
    (hr.1.comp axis_meas).add_const _
  have hy : Measurable (fun m => |((play d j.2 m).site (point d r k (axis m)) : ℝ) - ix.2|) :=
    (measurable_of_countable (fun x : ℤ => |(x : ℝ) - ix.2|)).comp
      ((read_site (pre d.H) (pre 0) j.2 hr).comp axis_meas)
  exact (close_meas d _ h i).inter ((close_meas d _ h j).inter
    ((measurableSet_Ioo.preimage ht).inter ((measurableSet_Ico.preimage ht).inter
    ((measurableSet_eq_fun ((read_site _ _ i.2 hr).comp axis_meas) measurable_const).inter
    ((measurableSet_le hy measurable_const).inter (distinct_meas _ _ _ hr))))))

lemma age_eq {d : Data} {t : ℝ} (ht : t ∈ Ioo 0 (d.H : ℝ)) (e : Bool) :
    age d (atLayer d t e) = t := by
  have he : t.toNNReal ≤ d.H := Real.toNNReal_le_iff_le_coe.mpr ht.2.le
  cases e <;>
    change -((d.H - t.toNNReal : Time) : ℝ) + d.H = t <;>
    rw [NNReal.coe_sub he,Real.coe_toNNReal _ ht.1.le] <;> ring

lemma age_face {d : Data} {c : Layer} (hc : IsLayer none c)
    (ht : age d c ∈ Ioo 0 (d.H : ℝ)) : ∃ e, atLayer d (age d c) e = c := by
  have hle := Real.toNNReal_le_iff_le_coe.mpr ht.2.le
  have he : -((d.H - (age d c).toNNReal : Time) : ℝ) = time c := by
    rw [NNReal.coe_sub hle, Real.coe_toNNReal _ ht.1.le,age]
    ring
  rcases hc with hb|ha|⟨h,_⟩
  · refine ⟨false,?_⟩
    change Shells.before _ = _
    exact (congrArg Shells.before he).trans hb.symm
  · refine ⟨true,?_⟩
    change after _ = _
    exact (congrArg after he).trans ha.symm
  · exact (h rfl).elim

lemma age_mono {a b : Layer} (d : Data) (h : a ≤ b) : age d a ≤ age d b :=
  add_le_add_left (Prod.Lex.monotone_fst _ _ h) _

/-- If the cut is precisely the left endpoint, take that integer itself
as the lower probe. In the first bin insist on a strictly positive age. -/
lemma lower {d : Data} {i : ℤ} {c : Layer} (ht : 0 < age d c) (hi : (i : ℝ) ≤ age d c) :
    ∃ r : ℚ, 0 < (r : ℝ) ∧ (i : ℝ) ≤ r ∧ before ((r : ℝ) - d.H) ≤ c := by
  suffices h : ∃ r : ℚ, 0 < (r : ℝ) ∧ (i : ℝ) ≤ r ∧ (r : ℝ) ≤ age d c by
    obtain ⟨r,h₁,h₂,h₃⟩ := h
    exact ⟨r,h₁,h₂,Prod.Lex.toLex_le_toLex'.mpr
      ⟨sub_le_iff_le_add.mpr h₃,fun _ => Fin.zero_le _⟩⟩
  by_cases hp : (0:ℝ) < i
  · exact ⟨i,by exact_mod_cast hp,by simp,by simpa using hi⟩
  obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn ht
  exact ⟨r,h₁,(not_lt.mp hp).trans h₁.le,h₂.le⟩

lemma hit_iff (P : UprightPaths.{u}) {d : Data} {h : ℝ} {ix : Index} {m : Counts} (hm : good m) :
    hit d h ix m ↔ ∃ t ∈ Ico (ix.1 : ℝ) ((ix.1 : ℝ)+1), d.encounter m h t ix.2 := by
  constructor
  · rintro ⟨i,j,r,k,hi,hj,ht,ht',hx,hy,ha⟩
    have hp := (near_iff (b := true) (h := h) (d := d) P hm _).mpr ⟨i,hi,rfl⟩
    have hq := (near_iff (b := false) (h := h) (d := d) P hm _).mpr ⟨j,hj,rfl⟩
    have hs := (distinct_iff hm hp.1 hq.1).mp ha
    have hc : IsLayer none (point d r k (axis m)) :=
      probe_isLayer (.inl rfl) (fullSpan d).2.1 k _
    obtain ⟨e,he⟩ := age_face hc ht
    refine ⟨_,ht',ht,e,_,_,hp,hq,?_⟩
    unfold atLayer at he
    rw [he]
    exact ⟨hx,hy,hs⟩
  · rintro ⟨t,ht,ht',e,p,q,hp,hq,hx,hy,ha⟩
    obtain ⟨i,hi,rfl⟩ := (near_iff P hm p).mp hp
    obtain ⟨j,hj,rfl⟩ := (near_iff P hm q).mp hq
    let c := atLayer d t e
    have he : age d c = t := age_eq ht' e
    obtain ⟨r,hr,hr',hl⟩ := lower (d := d) (c := c) (he.symm ▸ ht'.1)
      (show (ix.1 : ℝ) ≤ age d c by rw [he]; exact ht.1)
    obtain ⟨k,_,hl',hu,ep,eq⟩ := probe_pair (axis_regular hm.1) hp.1.1 hq.1.1 (.inl rfl) hl (post 0)
    have hlow : (r : ℝ) ≤ age d (point d r k (axis m)) := by
      have h' := age_mono d hl'
      change (r : ℝ) - d.H + d.H ≤ _ at h'
      rwa [sub_add_cancel] at h'
    have hup := (age_mono d hu).trans_eq he
    refine ⟨i,j,r,k,hi,hj,⟨hr.trans_le hlow,hup.trans_lt ht'.2⟩,
      ⟨hr'.trans hlow,hup.trans_lt ht.2⟩,ep.trans hx,?_,?_⟩
    · rw [show (play d j.2 m).site (point d r k (axis m)) = _ from eq]
      exact hy
    · have hd : distinct d i.2 j.2 (fun _ => c) m := (distinct_iff hm hp.1 hq.1).mpr ha
      exact fun l hlo hle => hd l hlo (hle.trans hu)

end Pairs

theorem pairReader (P : UprightPaths.{u}) (d : Data) (h : ℝ) :
    ∃ E : Set (Index × Counts), MeasurableSet E ∧
      ∀ m, good m → ∀ ix, (ix,m) ∈ E ↔ ix ∈ d.pairs h m := by
  refine ⟨{p | Pairs.hit d h p.1 p.2},?_,?_⟩
  · have he : {p : Index × Counts | Pairs.hit d h p.1 p.2} =
        ⋃ ix : Index, {ix} ×ˢ {m | Pairs.hit d h ix m} := by ext p; simp
    rw [he]
    exact MeasurableSet.iUnion fun ix => (measurableSet_singleton _).prod (Pairs.hit_meas d h ix)
  · exact fun m hm => fun _ => Pairs.hit_iff P hm

end TetrominoDeposition.Sh.Upright.Cuts
