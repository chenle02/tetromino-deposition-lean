/-
Le Chen. Square V.3, local names for both sides of a launch. Book, Chapter 20. Adapted from
Shells.Interior.BandStamp and Mix.Interior.LightReads.
-/
module

public import TetrominoDeposition.Sh.PanelBands.Base
public import TetrominoDeposition.Shells.Interior.FlowVertex
public import TetrominoDeposition.Shells.Diameter.SeeWide

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Sh.PanelBands.Select

open Cell (AxisZ)
open Graphical Shells Anchor
open Shells.Interior (Vertex flow_times)
open Shells.Diameter (Occurrence occurrence_of_launch LayerRead layer_before layer_after)

variable {X : AxisZ} {a b t : ℝ} {J : Set ℤ} {n m : Counts}

def launches (a b : ℝ) (J : Set ℤ) (X : AxisZ) : Set ℝ :=
  {t | t ∈ Icc a b ∧ ∃ z ∈ J, ∃ e, Launch X t (z,e)}

lemma launches_finite (hX : RegularAxis X) (hJ : J.Finite) :
    (launches a b J X).Finite := by
  refine (hJ.biUnion fun i _ => flow_times hX a b i).subset ?_
  rintro t ⟨ht,z,hz,h⟩
  exact mem_iUnion₂.mpr ⟨z,hz,ht,h⟩

lemma launches_iff (hn : regular n) (hb : b ≤ 0) :
    t ∈ launches a b J (axis n) ↔
      ∃ u : Time, -(u:ℝ) = t ∧ -(u:ℝ) ∈ Icc a b ∧ ∃ z ∈ J, ring n z u := by
  constructor
  · rintro ⟨ht,z,hz,e,hl⟩
    let u := (-t).toNNReal
    have hu : -(u:ℝ) = t := by
      simp [u,Real.coe_toNNReal _ (neg_nonneg.mpr (ht.2.trans hb))]
    rw [← hu] at hl ht
    exact ⟨u,hu,ht,z,hz,((launch_pre hn u z e).mp hl).1⟩
  · rintro ⟨u,rfl,hu,z,hz,hr⟩
    exact ⟨hu,z,hz,true,(launch_pre hn u z true).mpr ⟨hr,rfl⟩⟩

lemma launches_local (hm : regular m) (hn : regular n) (hb : b ≤ 0)
    (he : ∀ z ∈ J, ∀ u : Time, -(u:ℝ) ∈ Icc a b → (ring m z u ↔ ring n z u)) :
    launches a b J (axis m) = launches a b J (axis n) := by
  ext t
  rw [launches_iff hm hb,launches_iff hn hb]
  exact exists_congr fun u => and_congr_right fun _ => and_congr_right fun hu =>
    exists_congr fun z => and_congr_right fun hz => he z hz u hu

/-- The extra index ensures that an empty search has value strictly below the band. -/
def candidate (a b : ℝ) (J : Set ℤ) (q : ℚ) : Option Occurrence → AxisZ → ℝ
  | none, _ => a-1
  | some j, X =>
    if j.active X ∧ j.stamp X ∈ Icc a b ∧ j.tag.1 ∈ J ∧ j.stamp X < q then j.stamp X else a-1

def latest (a b : ℝ) (J : Set ℤ) (q : ℚ) (X : AxisZ) : ℝ :=
  ⨆ j, candidate a b J q j X

lemma latest_meas (a b : ℝ) (J : Set ℤ) (q : ℚ) : Measurable (latest a b J q) := by
  refine Measurable.iSup (f := candidate a b J q) fun j => ?_
  cases j with
  | none => exact measurable_const
  | some j =>
    exact Measurable.ite (j.active_meas.inter ((j.stamp_meas measurableSet_Icc).inter
      ((MeasurableSet.const _).inter (measurableSet_lt j.stamp_meas measurable_const))))
      j.stamp_meas measurable_const

lemma latest_eq (hX : RegularAxis X) (a b : ℝ) (J : Set ℤ) (q : ℚ) :
    latest a b J q X = sSup (insert (a-1) (launches a b J X ∩ Iio (q:ℝ))) := by
  change sSup (range (fun j => candidate a b J q j X)) = _
  congr 1
  ext t
  constructor
  · rintro ⟨_|j,rfl⟩
    · exact Or.inl rfl
    simp only [candidate]
    split
    · rename_i h
      exact Or.inr ⟨⟨h.2.1,j.tag.1,h.2.2.1,j.tag.2,j.launch hX h.1⟩,h.2.2.2⟩
    · exact Or.inl rfl
  · rintro (rfl|⟨⟨ht,z,hz,e,hl⟩,hq⟩)
    · exact ⟨none,rfl⟩
    obtain ⟨j,hj,rfl,he⟩ := occurrence_of_launch hX hl
    have h : j.tag.1 ∈ J := by rw [he]; exact hz
    exact ⟨some j,ite_eq_left ⟨hj,ht,h,hq⟩⟩

/-- Finiteness gives a rational cut immediately to the right of any chosen launch. -/
lemma latest_exists (hX : RegularAxis X) (hJ : J.Finite) (ht : t ∈ launches a b J X) :
    ∃ q, latest a b J q X = t := by
  have hf := ((launches_finite (a := a) (b := b) hX hJ).inter_of_left (Ioi t)).insert (t+1)
  obtain ⟨x,hx,hm⟩ := hf.toFinset.exists_min_image id
    ⟨_,hf.mem_toFinset.mpr (mem_insert _ _)⟩
  have htx : t < x := by
    rcases hf.mem_toFinset.mp hx with rfl|h
    · exact lt_add_one _
    · exact h.2
  obtain ⟨q,hq,hqx⟩ := exists_rat_btwn htx
  refine ⟨q,(latest_eq hX a b J q).trans (IsGreatest.csSup_eq ⟨Or.inr ⟨ht,hq⟩,?_⟩)⟩
  rintro u (rfl|⟨hu,huq⟩)
  · exact (sub_le_self _ zero_le_one).trans ht.1.1
  · exact le_of_not_gt fun htu => (lt_trans huq hqx).not_ge
      (hm u (hf.mem_toFinset.mpr (Or.inr ⟨hu,htu⟩)))

/-- A face, or one side of the last launch strictly before a rational cut.
The code does not use the global index of any arrival. -/
abbrev Token := Bool × Option ℚ

def moment (a b : ℝ) (J : Set ℤ) (s : Token) (X : AxisZ) : ℝ :=
  let edge := if s.1 then b else a
  match s.2 with
  | none => edge
  | some q => if latest a b J q X = a-1 then edge else latest a b J q X

def cut (a b : ℝ) (J : Set ℤ) (s : Token) (X : AxisZ) : Layer :=
  if s.1 then after (moment a b J s X) else before (moment a b J s X)

lemma moment_meas (a b : ℝ) (J : Set ℤ) (s : Token) : Measurable (moment a b J s) := by
  rcases s with ⟨e,_|q⟩
  · exact measurable_const
  · exact Measurable.ite (measurableSet_eq_fun (latest_meas a b J q) measurable_const)
      measurable_const (latest_meas a b J q)

lemma cut_read (a b : ℝ) (J : Set ℤ) (s : Token) : LayerRead (cut a b J s) := by
  rcases s with ⟨_|_,q⟩
  · exact layer_before (moment_meas a b J (false,q))
  · exact layer_after (moment_meas a b J (true,q))

lemma moment_local {Y : AxisZ} (hX : RegularAxis X) (hY : RegularAxis Y)
    (he : launches a b J X = launches a b J Y) (s : Token) :
    moment a b J s X = moment a b J s Y := by
  rcases s with ⟨e,_|q⟩
  · rfl
  · simp only [moment,latest_eq hX,latest_eq hY,he]

lemma cut_exists (hX : RegularAxis X) (hJ : J.Finite) {c : Layer} {i : ℤ}
    (h : Vertex a b J X c i) : ∃ s, cut a b J s X = c := by
  rcases h.2 with rfl|rfl|⟨t,ht,z,hz,e,hl,hc⟩
  · exact ⟨(false,none),rfl⟩
  · exact ⟨(true,none),rfl⟩
  obtain ⟨q,hq⟩ := latest_exists hX hJ (show t ∈ launches a b J X from ⟨ht,z,hz,e,hl⟩)
  have hn : t ≠ a-1 := ((sub_lt_self a zero_lt_one).trans_le ht.1).ne'
  rcases hc with rfl|rfl
  · exact ⟨(false,some q),by simp [cut,moment,hq,hn]⟩
  · exact ⟨(true,some q),by simp [cut,moment,hq,hn]⟩

lemma cut_vertex (hn : regular n) (hb : b ≤ 0) (hJ : J.Finite) (s : Token)
    {i : ℤ} (hi : i ∈ J) : AnchorPanel.vertex n a b J (cut a b J s (axis n)) i := by
  refine ⟨hi,?_⟩
  rcases s with ⟨e,_|q⟩
  · cases e
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hX := axis_regular hn
  have hf := ((launches_finite (a := a) (b := b) hX hJ).inter_of_left (Iio (q:ℝ))).insert (a-1)
  have hs : latest a b J q (axis n) ∈ insert (a-1) (launches a b J (axis n) ∩ Iio (q:ℝ)) := by
    rw [latest_eq hX]
    exact Set.Nonempty.csSup_mem ⟨_,mem_insert _ _⟩ hf
  by_cases he : latest a b J q (axis n) = a-1
  · cases e <;> simp [cut,moment,he]
  obtain ⟨u,hu,ht,hr⟩ := (launches_iff hn hb).mp ((mem_insert_iff.mp hs).resolve_left he).1
  refine Or.inr (Or.inr ⟨u,ht,hr,?_⟩)
  cases e <;> simp [cut,moment,he,pre,post,hu]

end TetrominoDeposition.Sh.PanelBands.Select
