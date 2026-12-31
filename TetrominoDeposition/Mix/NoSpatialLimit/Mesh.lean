/-
Le Chen. T:no-spatial-limit, Chapter 12. A locally uniform limit in law, continuous at zero,
forces the adjacent gap to vanish.
-/
module

public import TetrominoDeposition.Mix.NoSpatialLimitTarget
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology Uniformity

namespace TetrominoDeposition.Mix.SpatialLimit

local notation "𝒦" => (Set.ofPred (fun s : Set ℝ => IsCompact s))
local notation "Paths" => UniformOnFun ℝ ℝ 𝒦
local notation "readAt" => UniformOnFun.toFun 𝒦

/-- Closed balls of integer radius exhaust all compact tests. This gives Portmanteau
on the full function space without requiring continuous or locally bounded paths. -/
private lemma compactTests : IsCountablyGenerated (𝓤 Paths) := by
  let t (n : ℕ) := Metric.closedBall (0 : ℝ) (n : ℝ)
  refine UniformOnFun.isCountablyGenerated_uniformity 𝒦 (t := t)
    (fun n => isCompact_closedBall _ _) ?_ ?_
  · exact fun _ _ h => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
  · intro s hs
    obtain ⟨r, hr⟩ := (show IsCompact s from hs).isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact ⟨n, hr.trans (Metric.closedBall_subset_closedBall hn)⟩

/-- Closure allows the direct use of the closed-set inequality. The countable mesh
is fixed in advance and includes the diagonal index. -/
private def bad (h : ℕ → ℝ) (m : ℕ) : Set Paths :=
  closure {f | ∃ n ≥ m, (1 : ℝ) / 2 < |readAt f (h n) - readAt f 0|}

private lemma escape {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    {f : Paths} (hf : ContinuousAt (readAt f) 0) :
    f ∉ ⋂ m, bad h m := by
  have small := (Metric.tendsto_nhds.mp (hf.tendsto.comp hh) (1 / 8) (by norm_num))
  obtain ⟨m, hm⟩ := eventually_atTop.1 small
  intro hbad
  have hK : insert 0 (range h) ∈ 𝒦 := hh.isCompact_insert_range
  have hnb := UniformOnFun.gen_mem_nhds _ 𝒦 f hK (Metric.dist_mem_uniformity
    (show (0 : ℝ) < 1 / 8 by norm_num))
  obtain ⟨g, hg, n, hn, hgap⟩ :=
    mem_closure_iff_nhds.mp (show f ∈ closure _ from mem_iInter.mp hbad m) _ hnb
  have h₀ : dist (readAt f 0) (readAt g 0) < 1 / 8 := hg 0 (mem_insert _ _)
  have hn' : dist (readAt f (h n)) (readAt g (h n)) < 1 / 8 :=
    hg _ (mem_insert_of_mem _ (mem_range_self n))
  have hfn : dist (readAt f (h n)) (readAt f 0) < 1 / 8 := hm n hn
  rw [Real.dist_eq, abs_lt] at h₀ hn' hfn
  exact (not_lt_of_ge (abs_le.mpr ⟨by linarith, by linarith⟩)) hgap

local instance : MeasurableSpace Paths := borel _
local instance : BorelSpace Paths := ⟨rfl⟩

/-- It suffices to approximate the observations at 0 and h n in probability.
We work with outer measures for the errors and never need their measurability. -/
lemma meshObstruction {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    {Y : (n : ℕ) → Ω n → ℤ → ℝ}
    (gap : 0 < liminf (fun n => P n {ω | 1 < |Y n ω 1 - Y n ω 0|}) atTop)
    (X : (n : ℕ) → Ω n → Paths)
    (matchPts : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (P n).real {ω |
      ε < |readAt (X n ω) 0 - Y n ω 0| ∨
      ε < |readAt (X n ω) (h n) - Y n ω 1|}) atTop (𝓝 0))
    {S : Type*} [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
    (Z : S → Paths) (hz : ∀ᵐ z ∂Q, ContinuousAt (readAt (Z z)) 0) :
    ¬ TendstoInDistribution X atTop Z P Q := by
  intro hd
  have : IsCountablyGenerated (𝓤 Paths) := compactTests
  let : PseudoMetricSpace Paths := UniformSpace.pseudoMetricSpace _
  let E (n : ℕ) := {ω | 1 / 4 < |readAt (X n ω) 0 - Y n ω 0| ∨
    1 / 4 < |readAt (X n ω) (h n) - Y n ω 1|}
  have hE : Tendsto (fun n => P n (E n)) atTop (𝓝 0) := by
    have he : Tendsto (fun n => (P n).real (E n)) atTop (𝓝 0) := matchPts (1/4) (by norm_num)
    have ht := ENNReal.tendsto_ofReal he
    rw [ENNReal.ofReal_zero] at ht
    exact ht.congr fun n => ofReal_measureReal (measure_ne_top _ _)
  have hclosed (m) : IsClosed (bad h m) := isClosed_closure
  have anti : Antitone (bad h) := by
    intro a b hab
    apply closure_mono
    rintro f ⟨k, hk, hk'⟩
    exact ⟨k, hab.trans hk, hk'⟩
  have hzero : (Q.map Z) (⋂ m, bad h m) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hd.aemeasurable_limit
      (MeasurableSet.iInter fun m => (hclosed m).measurableSet)]
    exact measure_eq_zero_iff_ae_notMem.mpr (hz.mono fun _ hf => escape hh hf)
  have ht := tendsto_measure_iInter_atTop (μ := Q.map Z)
    (fun m => (hclosed m).measurableSet.nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [hzero] at ht
  apply gap.not_ge
  refine ge_of_tendsto' ht fun m => ?_
  have port := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hd.tendsto (hclosed m)
  change limsup (fun n => (P n).map (X n) (bad h m)) atTop ≤ Q.map Z (bad h m) at port
  have bound : ∀ᶠ n in atTop, P n {ω | 1 < |Y n ω 1 - Y n ω 0|} ≤
      P n (E n) + (P n).map (X n) (bad h m) := by
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [Measure.map_apply_of_aemeasurable (hd.forall_aemeasurable n) (hclosed m).measurableSet]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hw
    by_cases he : ω ∈ E n
    · exact Or.inl he
    right
    refine subset_closure ⟨n, hn, ?_⟩
    change 1 < |Y n ω 1 - Y n ω 0| at hw
    simp only [E, mem_ofPred_eq, not_or, not_lt, abs_le] at he
    by_contra! hle
    rw [abs_le] at hle
    exact hw.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)
  refine le_trans liminf_le_limsup ?_
  refine (limsup_le_limsup bound).trans ?_
  exact (ENNReal.limsup_add_of_left_tendsto_zero hE
    (fun n => (P n).map (X n) (bad h m))).le.trans port

end TetrominoDeposition.Mix.SpatialLimit
