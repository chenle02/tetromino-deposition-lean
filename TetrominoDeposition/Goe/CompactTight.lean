/-
Le Chen. T:goe-flat, L:goe-compact, step 3, compactness: laws on a complete metric space are tight
if at each radius finitely many balls carry almost all the mass; and functions on a compact space
with one bound and one modulus lie in finitely many balls. No model. Book, Chapter 18.
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe

/-- Finitely many closed balls at each radius. -/
lemma tight_of_nets {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace E]
    {S : Set (Measure E)}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ r : ℝ, 0 < r → ∃ F : Set E, F.Finite ∧
      ∀ μ ∈ S, μ (⋃ f ∈ F, closedBall f r)ᶜ ≤ ε) : IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨e, he, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose F hF hμ using fun m : ℕ => h (e m) (he m) (1 / (m + 1)) Nat.one_div_pos_of_nat
  refine ⟨⋂ m, ⋃ f ∈ F m, closedBall f (1 / ((m : ℝ) + 1)), ?_, fun μ hm => ?_⟩
  · refine TotallyBounded.isCompact_of_isClosed ?_
      (isClosed_iInter fun m => (hF m).isClosed_biUnion fun f _ => isClosed_closedBall)
    rw [Metric.totallyBounded_iff]
    intro r hr
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    refine ⟨F m, hF m, (iInter_subset _ m).trans ?_⟩
    exact iUnion₂_mono fun f _ => closedBall_subset_ball hm
  · rw [compl_iInter]
    exact (measure_iUnion_le _).trans ((tsum_le_tsum fun m => hμ m μ hm).trans hsum.le)

/-- For a sequence of finite measures it is enough to treat all large indices. -/
lemma tight_of_eventually {E : Type*} [MetricSpace E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : ℕ → Measure E}
    [∀ m, IsFiniteMeasure (μ m)]
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ r : ℝ, 0 < r → ∃ F : Set E, F.Finite ∧
      ∀ᶠ m in atTop, μ m (⋃ f ∈ F, closedBall f r)ᶜ ≤ ε) : IsTightMeasureSet (range μ) := by
  refine tight_of_nets fun ε hε r hr => ?_
  obtain ⟨F, hF, h1⟩ := h ε hε r hr
  obtain ⟨n, hn⟩ := eventually_atTop.1 h1
  have one (m : ℕ) : ∃ G : Set E, G.Finite ∧ μ m (⋃ f ∈ G, closedBall f r)ᶜ ≤ ε := by
    obtain ⟨Q, hQ, hle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := μ m)) ε hε
    obtain ⟨G, -, hG, hcov⟩ := finite_cover_balls_of_compact hQ hr
    refine ⟨G, hG, (measure_mono (compl_subset_compl.2 (hcov.trans ?_))).trans (hle _ rfl)⟩
    exact iUnion₂_mono fun f _ => ball_subset_closedBall
  choose G hG hle using one
  refine ⟨F ∪ ⋃ m ∈ Finset.range n, G m,
    hF.union ((Finset.finite_toSet _).biUnion fun m _ => hG m), ?_⟩
  rintro _ ⟨m, rfl⟩
  rcases lt_or_ge m n with hm | hm
  · refine (measure_mono (compl_subset_compl.2 ?_)).trans (hle m)
    exact biUnion_subset_biUnion_left fun f hf =>
      .inr (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hm, hf⟩)
  · refine (measure_mono (compl_subset_compl.2 ?_)).trans (hn m hm)
    exact biUnion_subset_biUnion_left subset_union_left

/-- One bound and one modulus: finitely many balls. -/
lemma net_of_modulus {K : Type*} [PseudoMetricSpace K] [CompactSpace K] {A ρ r : ℝ}
    (hρ : 0 < ρ) (hr : 0 < r) : ∃ F : Set C(K, ℝ), F.Finite ∧
      {f : C(K, ℝ) | (∀ z, |f z| ≤ A) ∧ ∀ z w, dist z w ≤ ρ → |f z - f w| ≤ r} ⊆
        ⋃ f ∈ F, closedBall f (3 * r) := by
  set T : Set C(K, ℝ) := {f | (∀ z, |f z| ≤ A) ∧ ∀ z w, dist z w ≤ ρ → |f z - f w| ≤ r}
  obtain ⟨G, -, hG, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := K)) hρ
  have := hG.fintype
  let Φ : C(K, ℝ) → G → ℝ := fun f g => f g
  have tb : TotallyBounded (Φ '' T) := by
    refine (isCompact_Icc (a := fun _ : G => -A) (b := fun _ => A)).totallyBounded.subset ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun g => (abs_le.1 (hf.1 g)).1, fun g => (abs_le.1 (hf.1 g)).2⟩
  obtain ⟨t, ht, hfin, hball⟩ := finite_approx_of_totallyBounded tb r hr
  choose! φ hφ using fun y (hy : y ∈ t) => ht hy
  refine ⟨φ '' t, hfin.image _, fun f hf => ?_⟩
  obtain ⟨y, hy, hd⟩ := mem_iUnion₂.1 (hball ⟨f, hf, rfl⟩)
  refine mem_iUnion₂.2 ⟨φ y, mem_image_of_mem _ hy, ?_⟩
  rw [mem_closedBall, ContinuousMap.dist_le (by positivity)]
  intro z
  obtain ⟨g, hg, hz⟩ := mem_iUnion₂.1 (hcov (mem_univ z))
  have d1 := hf.2 z g (mem_ball.1 hz).le
  have d2 := (hφ y hy).1.2 g z (by rw [dist_comm]; exact (mem_ball.1 hz).le)
  have d3 : |f g - φ y g| ≤ r := by
    have h1 : dist (Φ f) (Φ (φ y)) < r := by rw [(hφ y hy).2]; exact hd
    have h2 := (dist_le_pi_dist (Φ f) (Φ (φ y)) ⟨g, hg⟩).trans h1.le
    rwa [Real.dist_eq] at h2
  rw [Real.dist_eq]
  calc |f z - φ y z| = |(f z - f g) + (f g - φ y g) + (φ y g - φ y z)| := by congr 1; ring
    _ ≤ |f z - f g| + |f g - φ y g| + |φ y g - φ y z| := abs_add_three _ _ _
    _ ≤ _ := by linarith

/-- The space of continuous functions on a compact space is separable. -/
lemma second_countable (K : Type*) [PseudoMetricSpace K] [CompactSpace K] :
    SecondCountableTopology C(K, ℝ) := by
  refine Metric.secondCountable_of_almost_dense_set fun ε hε => ?_
  have h3 : 0 < ε / 3 := by positivity
  choose F hF hcov using fun p : ℕ × ℕ => net_of_modulus (K := K) (A := (p.1 : ℝ))
    (Nat.one_div_pos_of_nat (α := ℝ) (n := p.2)) h3
  refine ⟨⋃ p, F p, countable_iUnion fun p => (hF p).countable, fun f => ?_⟩
  obtain ⟨a, ha⟩ := exists_nat_ge ‖f‖
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 3) h3
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt hρ
  obtain ⟨g, hg, hd⟩ := mem_iUnion₂.1 (hcov (a, b) (show f ∈ _ from
    ⟨fun z => (f.norm_coe_le_norm z).trans ha, fun z w h => (hu (h.trans_lt hb)).le⟩))
  refine ⟨g, mem_iUnion.2 ⟨_, hg⟩, ?_⟩
  have := mem_closedBall.1 hd
  linarith

/-- A random continuous function on a compact space is measurable if each of its values is. -/
lemma measurable_of_values {K Z : Type*} [PseudoMetricSpace K] [CompactSpace K]
    [MeasurableSpace Z] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] {g : Z → C(K, ℝ)}
    (h : ∀ z, Measurable fun a => g a z) : Measurable g := by
  have := second_countable K
  have ball (f : C(K, ℝ)) {r : ℝ} (hr : 0 ≤ r) : MeasurableSet (g ⁻¹' closedBall f r) := by
    obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense K
    have e : g ⁻¹' closedBall f r = ⋂ z ∈ D, {a | dist (g a z) (f z) ≤ r} := by
      ext a
      simp only [mem_preimage, mem_closedBall, mem_iInter]
      rw [ContinuousMap.dist_le hr]
      refine ⟨fun h1 z _ => h1 z, fun h1 z => ?_⟩
      have hc : IsClosed {z | dist (g a z) (f z) ≤ r} :=
        isClosed_le ((g a).continuous.dist f.continuous) continuous_const
      exact hc.closure_subset_iff.2 (fun z hz => h1 z hz) (hd z)
    rw [e]
    exact MeasurableSet.biInter hD fun z _ =>
      measurableSet_le ((h z).dist measurable_const) measurable_const
  refine measurable_of_isOpen fun U hU => ?_
  obtain ⟨E, hE, hd⟩ := TopologicalSpace.exists_countable_dense C(K, ℝ)
  have e : U = ⋃ f ∈ E, ⋃ m : ℕ, ⋃ _ : closedBall f (1 / ((m : ℝ) + 1)) ⊆ U,
      closedBall f (1 / ((m : ℝ) + 1)) := by
    refine Subset.antisymm (fun f hf => ?_)
      (iUnion₂_subset fun f _ => iUnion₂_subset fun m hm => hm)
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU f hf
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hr)
    obtain ⟨f', hf', hd'⟩ := hd.exists_dist_lt f (Nat.one_div_pos_of_nat (α := ℝ) (n := m))
    simp only [mem_iUnion]
    refine ⟨f', hf', m, fun q hq => hsub ?_, mem_closedBall.2 hd'.le⟩
    rw [mem_ball]
    have := dist_triangle q f' f
    rw [dist_comm f' f] at this
    linarith [mem_closedBall.1 hq]
  rw [e]
  simp only [preimage_iUnion]
  exact MeasurableSet.biUnion hE fun f _ => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun _ => ball f (by positivity)

end TetrominoDeposition.Goe
