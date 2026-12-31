/-
Le Chen. New clocks in a box of space and time. The conditional probability given the
clocks outside the box is an integral over a second copy. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchParity
public import TetrominoDeposition.Shells.Selected.PatchSample
public import TetrominoDeposition.Shells.Insertion.SplitSide
public import TetrominoDeposition.Shells.CuttingPlanarity.Adjacent
public import TetrominoDeposition.Cell.PairExchange

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ RecordZ Tag)
open Graphical (Counts Time)
open Shells
open Shells.Selected

open scoped Classical in
/-- The two cuts of a half which exchange the elapsed times (a,b] at the sites F. -/
def boxCuts (a b : ℝ) (F : Set ℤ) : List PatchCut :=
  [fun i => if i ∈ F then b.toNNReal else 0,fun i => if i ∈ F then a.toNNReal else 0]

lemma boxCuts_flip {a b : ℝ} (hab : a ≤ b) (F : Set ℤ) {t : Time} (ht : 0 < t) (i : ℤ) :
    patchFlip t i (boxCuts a b F) ↔ i ∈ F ∧ a < t ∧ (t:ℝ) ≤ b := by
  have h (c : ℝ) : t ≤ c.toNNReal ↔ (t:ℝ) ≤ c := Real.le_toNNReal_iff_coe_le' ht
  by_cases hi : i ∈ F
  · by_cases h1 : (t:ℝ) ≤ b <;> by_cases h2 : (t:ℝ) ≤ a <;>
      simp [boxCuts,patchFlip,hi,h,h1,h2,not_lt.mpr, lt_of_not_ge]
    exact h1 (h2.trans hab)
  · simp [boxCuts,patchFlip,hi,ht.ne']

/-- Times whose clocks are exchanged. Only the end points depend on the half. -/
def InSpan (lo hi t : ℝ) : Prop := if 0 < t then lo < t ∧ t ≤ hi else lo ≤ t ∧ t < hi

lemma InSpan.mem {lo hi t : ℝ} (h : InSpan lo hi t) : t ∈ Icc lo hi := by
  unfold InSpan at h
  split at h
  · exact ⟨h.1.le,h.2⟩
  · exact ⟨h.1,h.2.le⟩

lemma inSpan_of {lo hi t : ℝ} (h : t ∈ Ioo lo hi) : InSpan lo hi t := by
  unfold InSpan
  split
  · exact ⟨h.1,h.2.le⟩
  · exact ⟨h.1.le,h.2⟩

/-- Exchange the clocks of two systems in the box. -/
def swapBox (lo hi : ℝ) (F : Set ℤ) (w : AxisZ × AxisZ) : AxisZ × AxisZ :=
  Ordered.rearrange (Prod.map (patchChain (boxCuts lo hi F)) (patchChain (boxCuts (-hi) (-lo) F))
    (Ordered.rearrange w))

/-- X with the clocks of Y in the box. -/
def fillBox (lo hi : ℝ) (F : Set ℤ) (X Y : AxisZ) : AxisZ := (swapBox lo hi F (X,Y)).1

/-- Both systems are regular, and they never ring together. -/
def Safe (X Y : AxisZ) : Prop := SafePair X.1 Y.1 ∧ SafePair X.2 Y.2

lemma Safe.left {X Y : AxisZ} (h : Safe X Y) : RegularAxis X := h.1.1.axis h.2.1

lemma Safe.right {X Y : AxisZ} (h : Safe X Y) : RegularAxis Y := h.1.2.1.axis h.2.2.1

lemma fill_safe (lo hi : ℝ) (F : Set ℤ) {X Y : AxisZ} (h : Safe X Y) :
    RegularAxis (fillBox lo hi F X Y) := by
  have h1 := (safe_chain h.1 (boxCuts lo hi F)).1
  have h2 := (safe_chain h.2 (boxCuts (-hi) (-lo) F)).1
  exact h1.1.axis h2.1

open scoped Classical in
lemma fill_launch {lo hi : ℝ} (hab : lo ≤ hi) (F : Set ℤ) {X Y : AxisZ} (h : Safe X Y)
    (t : ℝ) (z : Tag) : Launch (fillBox lo hi F X Y) t z ↔
      if InSpan lo hi t ∧ z.1 ∈ F then Launch Y t z else Launch X t z := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hd : 0 < Insertion.Split.dir false t := by simpa [Insertion.Split.dir] using ht
    have hp : 0 < (Insertion.Split.dir false t).toNNReal := Real.toNNReal_pos.mpr hd
    have he : ((Insertion.Split.dir false t).toNNReal:ℝ) = -t := Real.coe_toNNReal _ hd.le
    rw [Insertion.Split.launch_side hd,Insertion.Split.launch_side hd,Insertion.Split.launch_side hd]
    refine ((safe_chain h.2 (boxCuts (-hi) (-lo) F)).2.1 _ z).trans ?_
    have hf := boxCuts_flip (neg_le_neg hab) F hp z.1
    have hs : InSpan lo hi t ∧ z.1 ∈ F ↔ patchFlip (Insertion.Split.dir false t).toNNReal z.1
        (boxCuts (-hi) (-lo) F) := by
      rw [hf,he,InSpan,ite_eq_right ht.not_gt]
      constructor
      · exact fun k => ⟨k.2,neg_lt_neg k.1.2,neg_le_neg k.1.1⟩
      · exact fun k => ⟨⟨neg_le_neg_iff.mp k.2.2,neg_lt_neg_iff.mp k.2.1⟩,k.1⟩
    simp only [hs]
    rfl
  · have h0 (Z : AxisZ) : ¬ Launch Z 0 z := fun k => CuttingPlanarity.launch_ne_zero k rfl
    split <;> simp [h0]
  · have hd : 0 < Insertion.Split.dir true t := by simpa [Insertion.Split.dir] using ht
    have hp : 0 < (Insertion.Split.dir true t).toNNReal := Real.toNNReal_pos.mpr hd
    have he : ((Insertion.Split.dir true t).toNNReal:ℝ) = t := Real.coe_toNNReal _ hd.le
    rw [Insertion.Split.launch_side hd,Insertion.Split.launch_side hd,Insertion.Split.launch_side hd]
    refine ((safe_chain h.1 (boxCuts lo hi F)).2.1 _ z).trans ?_
    have hf := boxCuts_flip hab F hp z.1
    have hs : InSpan lo hi t ∧ z.1 ∈ F ↔ patchFlip (Insertion.Split.dir true t).toNNReal z.1
        (boxCuts lo hi F) := by
      rw [hf,he,InSpan,ite_eq_left ht]
      tauto
    simp only [hs]
    rfl

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval}

lemma swapBox_law (h : MarkedClocks α P N B) (lo hi : ℝ) (F : Set ℤ) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    MeasurePreserving (swapBox lo hi F) (μ.prod μ) (μ.prod μ) := by
  have := Cell.stored_prob h
  have e := Cell.pair_rows (P.map (Cell.stored N B))
  exact e.comp (((patchChain_law h _).prod (patchChain_law h _)).comp e)

lemma fillBox_law (h : MarkedClocks α P N B) (lo hi : ℝ) (F : Set ℤ) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    MeasurePreserving (fun w : AxisZ × AxisZ => fillBox lo hi F w.1 w.2) (μ.prod μ) μ := by
  have := Cell.stored_prob h
  exact measurePreserving_fst.comp (swapBox_law h lo hi F)

/-- On the original space almost every two samples are regular and never ring together. -/
lemma safe_ae (h : MarkedClocks α P N B) :
    let k := Prod.map (Cell.stored N B) (Cell.stored N B)
    ∀ᵐ w ∂(P.prod P).prod (P.prod P), Safe (k w.1) (k w.2) := by
  intro k
  have e := (Cell.pair_rows P).quasiMeasurePreserving
  have h1 := e.ae ((Measure.quasiMeasurePreserving_fst (μ := P.prod P) (ν := P.prod P)).ae
    (safe_pair_ae h))
  have h2 := e.ae ((Measure.quasiMeasurePreserving_snd (μ := P.prod P) (ν := P.prod P)).ae
    (safe_pair_ae h))
  filter_upwards [h1,h2] with w k1 k2
  exact ⟨k1,k2⟩

/-- Reads only the clocks outside the closed box. -/
def OffBox {R : Type*} (lo hi : ℝ) (F : Set ℤ) (g : AxisZ → R) : Prop :=
  ∀ X Y, RegularAxis X → RegularAxis Y →
    (∀ t (z : Tag), ¬ (t ∈ Icc lo hi ∧ z.1 ∈ F) → (Launch X t z ↔ Launch Y t z)) → g X = g Y

lemma OffBox.fill {R : Type*} {lo hi : ℝ} {F : Set ℤ} {g : AxisZ → R} (hg : OffBox lo hi F g)
    (hab : lo ≤ hi) {X Y : AxisZ} (h : Safe X Y) : g (fillBox lo hi F X Y) = g X := by
  classical
  refine hg _ _ (fill_safe lo hi F h) h.left fun t z hz => ?_
  rw [fill_launch hab F h,ite_eq_right fun k => hz ⟨k.1.mem,k.2⟩]

lemma sample_law (h : MarkedClocks α P N B) :
    let Q := P.map (Cell.stored N B)
    MeasurePreserving (Prod.map (Cell.stored N B) (Cell.stored N B)) (P.prod P) (Q.prod Q) := by
  have hm := Cell.stored_meas h
  have := Cell.stored_prob h
  have e : MeasurePreserving (Cell.stored N B) P (P.map (Cell.stored N B)) := ⟨hm,rfl⟩
  exact e.prod e

/-- A measurable reader of the outside does not see the filling. -/
lemma fill_ae (h : MarkedClocks α P N B) {lo hi : ℝ} (hab : lo ≤ hi) {F : Set ℤ}
    {g : AxisZ → ℝ≥0∞} (hm : Measurable g) (hg : OffBox lo hi F g) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    ∀ᵐ w ∂μ.prod μ, g (fillBox lo hi F w.1 w.2) = g w.1 := by
  intro Q μ
  have := Cell.stored_prob h
  have e := sample_law h
  have e2 := e.prod e
  have hs : MeasurableSet {w : AxisZ × AxisZ | g (fillBox lo hi F w.1 w.2) = g w.1} :=
    measurableSet_eq_fun (hm.comp (fillBox_law h lo hi F).measurable) (hm.comp measurable_fst)
  rw [← e2.map_eq]
  refine (ae_map_iff e2.measurable.aemeasurable hs).mpr ?_
  filter_upwards [safe_ae h] with w hw
  exact hg.fill hab hw

/-- The tower property. The inner integral is the conditional expectation given
the clocks outside the box. -/
lemma fill_tower (h : MarkedClocks α P N B) {lo hi : ℝ} (hab : lo ≤ hi) {F : Set ℤ}
    {f g : AxisZ → ℝ≥0∞} (hf : Measurable f) (hm : Measurable g) (hg : OffBox lo hi F g) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    ∫⁻ X, g X * f X ∂μ = ∫⁻ X, g X * ∫⁻ Y, f (fillBox lo hi F X Y) ∂μ ∂μ := by
  intro Q μ
  have := Cell.stored_prob h
  have e := fillBox_law h lo hi F
  have hj : Measurable fun w : AxisZ × AxisZ => f (fillBox lo hi F w.1 w.2) := hf.comp e.measurable
  calc ∫⁻ X, g X * f X ∂μ
      = ∫⁻ w, g (fillBox lo hi F w.1 w.2) * f (fillBox lo hi F w.1 w.2) ∂μ.prod μ :=
        (e.lintegral_comp (hm.mul hf)).symm
    _ = ∫⁻ w, g w.1 * f (fillBox lo hi F w.1 w.2) ∂μ.prod μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [fill_ae h hab hm hg] with w hw
        rw [hw]
    _ = ∫⁻ X, ∫⁻ Y, g X * f (fillBox lo hi F X Y) ∂μ ∂μ :=
        lintegral_prod _ ((hm.comp measurable_fst).mul hj).aemeasurable
    _ = _ := by
        refine lintegral_congr fun X => ?_
        exact lintegral_const_mul _ (hj.comp measurable_prodMk_left)

/-- A larger box: filling it averages over the filling of a smaller one. -/
lemma fill_average (h : MarkedClocks α P N B) (lo hi : ℝ) (F : Set ℤ)
    {f : AxisZ → ℝ≥0∞} (hf : Measurable f) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    ∫⁻ X, f X ∂μ = ∫⁻ X, ∫⁻ Y, f (fillBox lo hi F X Y) ∂μ ∂μ := by
  intro Q μ
  have := Cell.stored_prob h
  have e := fillBox_law h lo hi F
  rw [← e.lintegral_comp hf]
  exact lintegral_prod _ (hf.comp e.measurable).aemeasurable

end Law

end TetrominoDeposition.Exchange
