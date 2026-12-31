/-
Le Chen. The local shortfall and the box event as decreasing local readers. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourCover.Request
public import TetrominoDeposition.Ring.ConditionalLocal.Inward
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Ring.FourCover

open Graphical Confined Box Lift Shortfall

/-- No path from the starting band, confined to J, beats h. -/
def shortTest (J : Set ℤ) (s t : Time) (z W h : ℝ) : Set Data :=
  {D | ¬ ∃ (x q : ℤ) (cs : List ℤ), |(x:ℝ) - z| ≤ W ∧ seen x (visits x cs) ⊆ J ∧
    h < (q:ℝ) ∧ reqD D s cs t x q}

lemma shortTest_meas (J : Set ℤ) (s t : Time) (z W h : ℝ) :
    MeasurableSet (shortTest J s t z W h) := by
  unfold shortTest
  exact (test_exists fun x => test_exists fun q => test_exists fun cs =>
    (test_const _).inter ((test_const _).inter ((test_const _).inter
      (reqD_meas s cs t x q)))).compl

lemma shortTest_lower {J : Set ℤ} {s t : Time} {z W h : ℝ} {D D' : Data} (hD : D ≤ D')
    (h' : D' ∈ shortTest J s t z W h) : D ∈ shortTest J s t z W h := by
  rintro ⟨x,q,cs,hx,hJ,hq,hr⟩
  exact h' ⟨x,q,cs,hx,hJ,hq,reqD_mono hD hr⟩

lemma shortTest_iff {J : Set ℤ} {s t : Time} (hst : s ≤ t) {z W h : ℝ}
    {n : Counts} (hn : regular n) (m : Cell.Bits) :
    localData J s t id n m ∈ shortTest J s t z W h ↔
      ∀ (x y q : ℤ) (V : Set ℤ), |(x:ℝ) - z| ≤ W → V ⊆ J →
        traceLine n m s (Ioc s t) x y q V → (q:ℝ) ≤ h := by
  constructor
  · rintro hT x y q V hx hV ⟨cs,hr,rfl⟩
    by_contra hq
    obtain ⟨a,ha,hreq⟩ := request_of_route hn hr Ioc_subset_Ioi_self
    exact hT ⟨x,q,cs,hx,hV,lt_of_not_ge hq,(reqD_local hV le_rfl le_rfl).mpr
      (hreq t (ha.elim (fun e => e.le.trans hst) (fun hu => hu.2)))⟩
  · rintro hB ⟨x,q,cs,hx,hV,hq,hreq⟩
    obtain ⟨y,r,hle,path⟩ := realize hn hst ((reqD_local hV le_rfl le_rfl).mp hreq)
    have := hB x y r _ hx hV path
    have hle' : (q:ℝ) ≤ r := Int.cast_le.mpr hle
    linarith

/-- Every requested path between two grid points obeys the bound. -/
def boxTest (J : Set ℤ) (s t : Time) (v d E : ℝ) : Set Data :=
  {D | ∀ k i j : ℕ, i ≤ j → j ≤ 2^k → ∀ (x q : ℤ) (cs : List ℤ), seen x (visits x cs) ⊆ J →
    reqD D (grid s t k i) cs (grid s t k j) x q →
    bound v d E (grid s t k i) (grid s t k j) x (x + cs.sum) q}

lemma boxTest_meas (J : Set ℤ) (s t : Time) (v d E : ℝ) :
    MeasurableSet (boxTest J s t v d E) := by
  unfold boxTest
  exact test_forall fun k => test_forall fun i => test_forall fun j =>
    test_imp (test_const _) (test_imp (test_const _) (test_forall fun x => test_forall fun q =>
      test_forall fun cs => test_imp (test_const _)
        (test_imp (reqD_meas _ cs _ x q) (test_const _))))

lemma boxTest_lower {J : Set ℤ} {s t : Time} {v d E : ℝ} {D D' : Data} (hD : D ≤ D')
    (h' : D' ∈ boxTest J s t v d E) : D ∈ boxTest J s t v d E :=
  fun k i j hij hj x q cs hJ hr => h' k i j hij hj x q cs hJ (reqD_mono hD hr)

lemma window_iff {J : Set ℤ} {s t a b : Time} (hs : s ≤ a) (hab : a ≤ b) (hb : b ≤ t)
    {v d E : ℝ} {n : Counts} (hn : regular n) (m : Cell.Bits) :
    (∀ (x q : ℤ) (cs : List ℤ), seen x (visits x cs) ⊆ J →
      reqD (localData J s t id n m) a cs b x q → bound v d E a b x (x + cs.sum) q) ↔
      paid n m J v d a b E := by
  constructor
  · rintro H x y q V hV ⟨cs,hr,rfl⟩
    have hy := route_end hr
    obtain ⟨a₀,ha,hreq⟩ := request_of_route hn hr Ioc_subset_Ioi_self
    have := H x q cs hV ((reqD_local hV hs hb).mpr
      (hreq b (ha.elim (fun e => e.le.trans hab) (fun hu => hu.2))))
    rwa [hy]
  · intro P x q cs hV hreq
    obtain ⟨r,hle,path⟩ := realize_end hn hab ((reqD_local hV hs hb).mp hreq)
    have := P x _ r _ hV path
    have hle' : (q:ℝ) ≤ r := Int.cast_le.mpr hle
    unfold bound at *
    linarith

private lemma extra_zero (s t : Time) (v : ℝ) :
    Tendsto (fun k : ℕ => 2*v*(((t-s)/2^k : Time) : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  simpa only [NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,mul_zero] using
    (h.const_div_atTop ((t-s : Time) : ℝ)).const_mul (2*v)

/-- The decreasing box reader reads all subintervals, as gridTest does. -/
lemma boxTest_iff (J : Set ℤ) {s t : Time} (hst : s ≤ t) {v d E : ℝ} (hv : 0 ≤ v)
    {n : Counts} (hn : regular n) (m : Cell.Bits) :
    localData J s t id n m ∈ boxTest J s t v d E ↔ allSubintervals J s t v d E n m := by
  constructor
  · intro h a b hs hab ht w hi ho hw x y q V hV hseg
    have hz : (q : ℝ) - v * ((b : ℝ) - a) - (E - d * |(x : ℝ) - y|) ≤ 0 := by
      apply ge_of_tendsto (extra_zero s t v)
      filter_upwards with k
      obtain ⟨i,j,hij,hj,hsi,hia,hstrict,hbj,hlen⟩ := round_grid k hs hab ht
      obtain ⟨r,hr,full⟩ := extend_segment hn hia hab hbj hi ho
        (fun ha => hstrict (hw ha).1) hseg
      have hpaid := (window_iff hsi (grid_mono s t k hij) (Returns.grid_end hst hj)
        hn m).mp (h k i j hij hj)
      have hbound := bound.shorten hv hr _ hlen (hpaid x y r V hV full)
      unfold bound at hbound
      linarith only [hbound]
    unfold bound
    linarith only [hz]
  · intro h k i j hij hj
    have hs : s ≤ grid s t k i := le_self_add
    have ht := Returns.grid_end hst hj
    apply (window_iff hs (grid_mono s t k hij) ht hn m).mpr
    intro x y q V hV hr
    exact h _ _ hs (grid_mono s t k hij) ht (Ioc (grid s t k i) (grid s t k j))
      (fun _ hz => ⟨hz.1,hz.2.le⟩)
      (fun _ hz => ⟨hz.1.le,hz.2⟩) (Ioc_subset_Ioc hs ht) x y q V hV
      ((segment_ordinary _ _ _ _ _ _ _ _).mpr hr)

lemma ringData_meas (L : ℕ) (J : Set ℤ) (s t : Time) : Measurable (ringData L J s t) := by
  classical
  have hm : Measurable (fun X : Cell.ClockField => fun z : Cell.Tag => X (rep L z.1,z.2)) :=
    Measurable.of_eval fun z => measurable_pi_apply _
  exact (Cell.region_meas (fun p => if p.1 ∈ J then Ioc s t else ∅)).comp hm

lemma ringData_field (L : ℕ) (J : Set ℤ) (s t : Time) (n : Counts) (m : Cell.Bits) :
    ringData L J s t (Cell.fieldOf n m) = localData J s t (rep L) n m := rfl

lemma ringData_insert (L : ℕ) (J : Set ℤ) (s t : Time) (p : Cell.Tag) (u : Time)
    (X : Cell.ClockField) : ringData L J s t X ≤ ringData L J s t (Cell.insertAt p u X) := by
  classical
  rintro ⟨q,a,b⟩
  dsimp only [ringData,Cell.region,Cell.insertAt]
  by_cases hc : a ≤ b ∧ Ioc a b ⊆ (if q.1 ∈ J then Ioc s t else ∅)
  · rw [ite_eq_left hc,ite_eq_left hc]
    have hj : (if p = (rep L q.1, q.2) ∧ u ≤ a then 1 else 0) ≤
        (if p = (rep L q.1, q.2) ∧ u ≤ b then 1 else 0) := by
      by_cases ha : p = (rep L q.1, q.2) ∧ u ≤ a
      · rw [ite_eq_left ha,ite_eq_left ⟨ha.1,ha.2.trans hc.1⟩]
      · rw [ite_eq_right ha]
        exact Nat.zero_le _
    omega
  · rw [ite_eq_right hc,ite_eq_right hc]

lemma ring_decreasing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α : unitInterval)
    (X : Ω → Cell.ClockField) (L : ℕ) (J : Set ℤ) (s t : Time) {E : Set Data}
    (hE : ∀ D D' : Data, D ≤ D' → D' ∈ E → D ∈ E) :
    Cell.MonotoneByInsertion P α X false {Y | ringData L J s t Y ∈ E} := by
  intro pt _
  refine Eventually.of_forall fun u => Eventually.of_forall fun ω => ?_
  rw [ite_eq_right (by decide)]
  exact hE _ _ (ringData_insert L J s t pt _ _)

end TetrominoDeposition.Ring.FourCover
