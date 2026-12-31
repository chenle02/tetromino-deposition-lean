/-
Le Chen. Small-ball positivity for two-sided Brownian motion, proof of Goe.LineSmall. The
space of continuous functions is separable, so some small weighted ball has positive
probability; when two independent copies fall in it, their difference over √2 is small, and it
is again a two-sided motion with the same law. Book, Chapter 18, where the proof is by a mesh.
-/
module

public import TetrominoDeposition.Goe.Line.Growth
public import TetrominoDeposition.Goe.Line.Exists
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.Line

variable {S S' : Type} [MeasurableSpace S] [MeasurableSpace S'] {Q : Measure S} {Q' : Measure S'}
  {V : ℝ≥0} {B : S → ℝ → ℝ} {B' : S' → ℝ → ℝ}

/-! ### The law of the path is unique -/

/-- A nonempty finite set of reals lies on an increasing sequence. -/
lemma sequence_through (J : Finset ℝ) (hJ : J.Nonempty) :
    ∃ t : ℕ → ℝ, Monotone t ∧ ∀ x ∈ J, ∃ m, t m = x := by
  have c : 0 < J.card := hJ.card_pos
  refine ⟨fun m => J.orderEmbOfFin rfl ⟨min m (J.card - 1), by omega⟩, fun i j h => ?_,
    fun x hx => ?_⟩
  · refine (J.orderEmbOfFin rfl).monotone ?_
    exact Fin.mk_le_mk.2 (min_le_min_right _ h)
  · rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin J rfl] at hx
    obtain ⟨i, rfl⟩ := hx
    refine ⟨i, ?_⟩
    exact congrArg _ (Fin.ext (min_eq_left (by omega)))

/-- Two motions of the same rate have the same path law. -/
theorem line_unique [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (hB : LineBrownian Q V B) (hB' : LineBrownian Q' V B') : Q.map B = Q'.map B' := by
  have p : IsProbabilityMeasure (Q'.map B') :=
    (Measure.isProbabilityMeasure_map_iff hB'.measurable.aemeasurable).2 inferInstance
  refine IsProjectiveLimit.unique (P := fun J => (Q'.map B').map J.restrict) (fun J => ?_)
    fun J => rfl
  obtain ⟨t, ht, cov⟩ := sequence_through (insert 0 J) ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨k, hk⟩ := cov 0 (Finset.mem_insert_self _ _)
  have cov' (x : J) : ∃ m, t m = x := cov x (Finset.mem_insert_of_mem x.2)
  choose m hm using cov'
  -- the values on J from the increments along the sequence
  let G : (ℕ → ℝ) → J → ℝ := fun v x =>
    ∑ i ∈ Finset.range (m x), v i - ∑ i ∈ Finset.range k, v i
  have mG : Measurable G := measurable_pi_iff.2 fun x => by unfold G; fun_prop
  have val {T : Type} [MeasurableSpace T] {R : Measure T} {X : T → ℝ → ℝ}
      (h : LineBrownian R V X) :
      J.restrict ∘ X = G ∘ fun s i => X s (t (i + 1)) - X s (t i) := by
    ext s x
    have a (n : ℕ) := Finset.sum_range_sub (fun i => X s (t i)) n
    simp only [Function.comp_apply, G, a, hm, hk, h.pinned, Finset.restrict]
    ring
  have id : IdentDistrib (fun s i => B s (t (i + 1)) - B s (t i))
      (fun s i => B' s (t (i + 1)) - B' s (t i)) Q Q' :=
    IdentDistrib.pi (fun i => (hB.gaussian _ _ (ht i.le_succ)).identDistrib
      (hB'.gaussian _ _ (ht i.le_succ))) (hB.independent.nat ht) (hB'.independent.nat ht)
  change (Q.map B).map J.restrict = (Q'.map B').map J.restrict
  rw [Measure.map_map (Finset.measurable_restrict J) hB.measurable,
    Measure.map_map (Finset.measurable_restrict J) hB'.measurable, val hB, val hB']
  exact (id.comp mG).map_eq

/-! ### The difference of two copies -/

theorem line_difference [IsProbabilityMeasure Q] (hB : LineBrownian Q V B) :
    LineBrownian (Q.prod Q) V fun q x => (√2)⁻¹ * (B q.1 x - B q.2 x) where
  measurable := measurable_pi_iff.2 fun x => (((value_meas hB x).comp measurable_fst).sub
    ((value_meas hB x).comp measurable_snd)).const_mul _
  continuous q := continuous_const.mul ((hB.continuous q.1).sub (hB.continuous q.2))
  pinned q := by simp [hB.pinned]
  independent n t ht := by
    have a := hB.independent n t ht
    have m (i : Fin n) : Measurable fun s => B s (t i.succ) - B s (t i.castSucc) :=
      (value_meas hB _).sub (value_meas hB _)
    have := (pairs_independent m m a a).comp (fun _ z => (√2)⁻¹ * (z.1 - z.2))
      fun _ => by fun_prop
    convert this using 2 with i
    ext q
    simp only [Function.comp_apply]
    ring
  gaussian x y h := by
    have m : Measurable fun s => B s y - B s x := (value_meas hB _).sub (value_meas hB _)
    have a : HasLaw (fun q : S × S => B q.1 y - B q.1 x) _ (Q.prod Q) :=
      (hB.gaussian x y h).comp (measurePreserving_fst (μ := Q) (ν := Q)).hasLaw
    have b : HasLaw (fun q : S × S => -(B q.2 y - B q.2 x)) _ (Q.prod Q) :=
      gaussianReal_neg ((hB.gaussian x y h).comp (measurePreserving_snd (μ := Q) (ν := Q)).hasLaw)
    have ind : IndepFun (fun q : S × S => B q.1 y - B q.1 x)
        (fun q : S × S => -(B q.2 y - B q.2 x)) (Q.prod Q) := indepFun_prod m m.neg
    have sum := gaussianReal_add_gaussianReal_of_indepFun ind a b
    have e : (fun q : S × S => (√2)⁻¹ * (B q.1 y - B q.2 y) - (√2)⁻¹ * (B q.1 x - B q.2 x)) =
        ((√2)⁻¹ * ·) ∘ ((fun q : S × S => B q.1 y - B q.1 x) +
          fun q : S × S => -(B q.2 y - B q.2 x)) := by
      ext q
      simp only [Function.comp_apply, Pi.add_apply]
      ring
    have n := a.aemeasurable.add b.aemeasurable
    refine ⟨by rw [e]; exact n.const_mul _, ?_⟩
    rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) n, sum,
      gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      push_cast
      simp only [inv_pow, Real.sq_sqrt (zero_le_two (α := ℝ))]
      ring

/-! ### The small ball -/

/-- Continuous functions with f(x)/x → 0: countably many weighted ε-balls cover them. -/
lemma countable_cover {e : ℝ} (he : 0 < e) : ∃ D : ℕ × ℕ → ℝ → ℝ, ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun z => f z / z) (Bornology.cobounded ℝ) (𝓝 0) →
    ∃ i, ∀ x, |f x - D i x| ≤ e * (1 + x ^ 2) := by
  let d := TopologicalSpace.denseSeq C(ℝ, ℝ)
  refine ⟨fun i => (Icc (-i.1 : ℝ) i.1).indicator (d i.2), fun f hf lim => ?_⟩
  have far : ∀ᶠ z in Bornology.cobounded ℝ, |f z| ≤ e * (1 + z ^ 2) := by
    filter_upwards [Metric.tendsto_nhds.1 lim e he,
      tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with z hz z0
    rw [Real.norm_eq_abs] at z0
    rw [Real.dist_eq, sub_zero, abs_div, div_lt_iff₀ z0] at hz
    refine hz.le.trans (mul_le_mul_of_nonneg_left ?_ he.le)
    nlinarith [sq_nonneg (|z| - 1), sq_abs z]
  obtain ⟨r, -, hr⟩ := (Filter.hasBasis_cobounded_norm (E := ℝ)).eventually_iff.1 far
  obtain ⟨N, hN⟩ := exists_nat_gt r
  have near := Metric.tendstoUniformlyOn_iff.1
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
      (tendsto_id (x := 𝓝 (⟨f, hf⟩ : C(ℝ, ℝ)))) (Icc (-N : ℝ) N) isCompact_Icc) e he
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (TopologicalSpace.denseRange_denseSeq C(ℝ, ℝ)).inter_nhds_nonempty near
  refine ⟨(N, n), fun x => ?_⟩
  by_cases hx : x ∈ Icc (-N : ℝ) N
  · simp only [indicator_of_mem hx]
    have := hn x hx
    rw [Real.dist_eq] at this
    exact this.le.trans (le_mul_of_one_le_right he.le (by nlinarith [sq_nonneg x]))
  · simp only [indicator_of_notMem hx, sub_zero]
    refine hr ?_
    have : (N : ℝ) < |x| := by
      by_contra c
      exact hx (abs_le.1 (not_lt.1 c))
    simpa using (hN.trans this).le

theorem small_ball [IsProbabilityMeasure Q] (hB : LineBrownian Q V B) {δ : ℝ} (hδ : 0 < δ) :
    0 < Q {s | ∀ x, |B s x| ≤ δ * (1 + x ^ 2)} := by
  obtain ⟨D, hD⟩ := countable_cover (half_pos hδ)
  let A (i : ℕ × ℕ) : Set S := {s | ∀ x, |B s x - D i x| ≤ δ / 2 * (1 + x ^ 2)}
  obtain ⟨i, hi⟩ : ∃ i, Q (A i) ≠ 0 := by
    by_contra c
    push Not at c
    have z : Q (⋃ i, A i) = 0 := measure_iUnion_null c
    have o : ∀ᵐ s ∂Q, s ∈ ⋃ i, A i := by
      filter_upwards [growth_limit hB] with s hs
      exact mem_iUnion.2 (hD _ (hB.continuous s) hs)
    have : ∀ᵐ _ ∂Q, False := by
      filter_upwards [o, measure_eq_zero_iff_ae_notMem.1 z] with s h h' using h' h
    exact IsProbabilityMeasure.ne_zero Q (by simpa using this)
  -- the event, read on the rationals
  let E : Set (ℝ → ℝ) := {f | ∀ q : ℚ, |f q| ≤ δ * (1 + (q : ℝ) ^ 2)}
  have mE : MeasurableSet E := by
    simp only [E, ofPred_forall]
    exact .iInter fun q => measurableSet_le
      (continuous_abs.measurable.comp (measurable_pi_apply (q : ℝ))) measurable_const
  have eq : {s | ∀ x, |B s x| ≤ δ * (1 + x ^ 2)} = B ⁻¹' E := by
    ext s
    refine ⟨fun h q => h q, fun h x => ?_⟩
    have cl : IsClosed {x : ℝ | |B s x| ≤ δ * (1 + x ^ 2)} :=
      isClosed_le (hB.continuous s).abs (by fun_prop)
    exact cl.closure_subset_iff.2 (by rintro _ ⟨q, rfl⟩; exact h q) (Rat.denseRange_cast x)
  rw [eq, ← Measure.map_apply hB.measurable mE, line_unique hB (line_difference hB),
    Measure.map_apply (line_difference hB).measurable mE]
  refine lt_of_lt_of_le ?_ (measure_mono (s := A i ×ˢ A i) ?_)
  · rw [Measure.prod_prod]
    exact pos_iff_ne_zero.2 (mul_ne_zero hi hi)
  · rintro ⟨s, s'⟩ ⟨h, h'⟩ q
    have a := abs_le.1 (h q)
    have b := abs_le.1 (h' q)
    have one : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
    have dif : |B s q - B s' q| ≤ δ * (1 + (q : ℝ) ^ 2) := abs_le.2 ⟨by linarith, by linarith⟩
    calc |(√2)⁻¹ * (B s q - B s' q)| = (√2)⁻¹ * |B s q - B s' q| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ |B s q - B s' q| := mul_le_of_le_one_left (abs_nonneg _) one
      _ ≤ _ := dif

/-- **Small-ball positivity.** -/
theorem lineSmall : LineSmall := fun _ _ _ _ _ _ hB _ hδ => small_ball hB hδ

end TetrominoDeposition.Goe.Line
