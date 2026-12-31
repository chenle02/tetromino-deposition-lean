/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Name actual
launch times inside a deterministic box by rational upper thresholds. Adapted from
Shells.Interior, BandStamp and FlowVertex.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofRead
public import TetrominoDeposition.Shells.Interior.BandLabels

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)

open Diameter (Region Occurrence occurrence_of_launch)
open Graphical (test_exists test_const)

variable {X Y : AxisZ} {a b t : ℝ} {J : Set ℤ}

def InBox (a b : ℝ) (J : Set ℤ) (j : Occurrence) (X : AxisZ) : Prop :=
  j.active X ∧ j.tag.1 ∈ J ∧ j.stamp X ∈ Icc a b

def times (a b : ℝ) (J : Set ℤ) (X : AxisZ) : Set ℝ :=
  {t | ∃ j : Occurrence, InBox a b J j X ∧ j.stamp X = t}

lemma inBox_meas (a b : ℝ) (J : Set ℤ) (j : Occurrence) :
    MeasurableSet {X | InBox a b J j X} :=
  j.active_meas.inter ((test_const (j.tag.1 ∈ J)).inter
    (measurableSet_Icc.preimage j.stamp_meas))

lemma times_iff (hx : RegularAxis X) :
    t ∈ times a b J X ↔ t ∈ Icc a b ∧ ∃ z ∈ J, ∃ e, Launch X t (z,e) := by
  constructor
  · rintro ⟨j,⟨h,hj,ht⟩,rfl⟩
    exact ⟨ht,j.tag.1,hj,j.tag.2,j.launch hx h⟩
  · rintro ⟨ht,z,hz,e,h⟩
    obtain ⟨j,hj,he,he'⟩ := occurrence_of_launch hx h
    exact ⟨j,⟨hj,by rw [he']; exact hz,he.symm ▸ ht⟩,he⟩

lemma times_finite (hx : RegularAxis X) (hJ : J.Finite) (a b : ℝ) :
    (times a b J X).Finite := by
  apply (hJ.biUnion (fun i _ => flow_times hx a b i)).subset
  intro t ht
  obtain ⟨h,z,hz,he⟩ := (times_iff hx).mp ht
  exact mem_iUnion₂.mpr ⟨z,hz,h,he⟩

lemma times_local (a b : ℝ) (J : Set ℤ) : (Region.mk a b J).Local (times a b J) := by
  intro X Y hX hY h
  ext t
  rw [times_iff hX,times_iff hY]
  exact and_congr_right fun ht => exists_congr fun z => and_congr_right fun hz =>
    exists_congr fun e => h _ ht (z,e) hz

lemma times_meas {f : AxisZ → ℝ} (hf : Measurable f) (a b : ℝ) (J : Set ℤ) :
    MeasurableSet {X | f X ∈ times a b J X} :=
  test_exists fun j : Occurrence =>
    (inBox_meas a b J j).inter (measurableSet_eq_fun j.stamp_meas hf)

/-- Include a lower fallback even for nonregular records. We test
membership in the actual set of times when using this as a launch. -/
def latest (a b : ℝ) (J : Set ℤ) (q : ℚ) (X : AxisZ) : ℝ :=
  sSup (insert a (times a b J X ∩ Iic (q:ℝ)))

lemma latest_meas (a b : ℝ) (J : Set ℤ) (q : ℚ) : Measurable (latest a b J q) := by
  refine measurable_of_Ioi fun x => ?_
  have he : latest a b J q ⁻¹' Ioi x =
      {_X : AxisZ | x < a} ∪ {X | ∃ j : Occurrence,
        InBox a b J j X ∧ j.stamp X ≤ (q:ℝ) ∧ x < j.stamp X} := by
    ext X
    have hb : BddAbove (insert a (times a b J X ∩ Iic (q:ℝ))) :=
      ⟨max a q,by
        rintro t (rfl|ht)
        · exact le_max_left _ _
        · exact ht.2.trans (le_max_right _ _)⟩
    rw [mem_preimage,mem_Ioi,latest,lt_csSup_iff hb (insert_nonempty _ _)]
    constructor
    · rintro ⟨t,rfl|⟨⟨j,hj,rfl⟩,hq⟩,h⟩
      · exact .inl h
      · exact .inr ⟨j,hj,hq,h⟩
    · rintro (h|⟨j,hj,hq,h⟩)
      · exact ⟨a,.inl rfl,h⟩
      · exact ⟨j.stamp X,.inr ⟨⟨j,hj,rfl⟩,hq⟩,h⟩
  rw [he]
  exact (test_const _).union (test_exists fun j : Occurrence =>
    (inBox_meas a b J j).inter ((measurableSet_le j.stamp_meas measurable_const).inter
      (measurableSet_lt measurable_const j.stamp_meas)))

lemma latest_exists (hx : RegularAxis X) (hJ : J.Finite) (ht : t ∈ times a b J X) :
    ∃ q : ℚ, latest a b J q X = t := by
  have hf := ((times_finite hx hJ a b).inter_of_left (Ioi t)).insert (t+1)
  obtain ⟨x,hx',hm⟩ := hf.toFinset.exists_min_image id
    ⟨t+1,hf.mem_toFinset.mpr (mem_insert _ _)⟩
  have htx : t < x := by
    rcases hf.mem_toFinset.mp hx' with rfl|h
    · exact lt_add_one _
    · exact h.2
  obtain ⟨q,hq,hqx⟩ := exists_rat_btwn htx
  refine ⟨q,le_antisymm (csSup_le (insert_nonempty _ _) ?_)
    (le_csSup ?_ (.inr ⟨ht,hq.le⟩))⟩
  · rintro s (rfl|⟨hs,hs'⟩)
    · exact ((times_iff hx).mp ht).1.1
    · exact le_of_not_gt fun h =>
        (hqx.trans_le (hm s (hf.mem_toFinset.mpr (.inr ⟨hs,h⟩)))).not_ge hs'
  · exact ((times_finite hx hJ a b |>.inter_of_left _).insert _).bddAbove

end TetrominoDeposition.Shells.Interior.BarBand
