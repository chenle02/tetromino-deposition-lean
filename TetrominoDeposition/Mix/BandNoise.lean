/-
Le Chen. Proof of L:exit-band, fourth part: over a short time the noise
of one site stays close to its last value, with an exponent of any size.
-/
module

public import TetrominoDeposition.Mix.CentredNoise
public import TetrominoDeposition.Mix.RedrawMesh

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {v : ℝ}

/-- On a grid. -/
lemma site_grid (h : CentredNoise v P N W) {g : ℕ → Time} (hg : Antitone g) (x : ℤ) {θ : ℝ}
    (hθ : 0 < θ) (c : ℝ) (k : ℕ) :
    P {ω | ∃ j ≤ k, c ≤ |W ω x (g 0) - W ω x (g j)|} ≤ ENNReal.ofReal
      (2 * Real.exp (((g 0 : ℝ) - g k) * (θ ^ 2 * Real.exp θ / 2) - θ * c)) := by
  have hm (t : Time) : Measurable fun ω => W ω x t := h.measurable.eval.eval
  let a := θ ^ 2 * Real.exp θ / 2
  have ha : 0 ≤ a := by positivity
  let u : ℕ → ℝ := fun i => ((g i : ℝ) - g (i+1)) * a
  have hu (i) : 0 ≤ u i :=
    mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hg i.le_succ))) ha
  have hs : ∑ i ∈ Finset.range k, u i = ((g 0 : ℝ) - g k) * a := by
    rw [← Finset.sum_mul, Finset.sum_range_sub' fun i => (g i : ℝ)]
  have one (η : ℝ) (hη : |η| = θ) :
      P {ω | ∃ j ≤ k, θ * c ≤ ∑ i ∈ Finset.range j, η * (W ω x (g i) - W ω x (g (i+1)))} ≤
        ENNReal.ofReal (Real.exp (((g 0 : ℝ) - g k) * a - θ * c)) := by
    rw [← hs]
    refine maximal_sum (fun i => ((hm _).sub (hm _)).const_mul η) ?_ hu ?_ _ k
    · exact (antitone_increments (h.increments x) hg).comp (fun _ y => η * y)
        fun _ => measurable_id.const_mul η
    · intro i
      obtain ⟨hi, hb⟩ := h.moments x (g (i+1)) (g i) (hg i.le_succ) η
      change (∫⁻ ω, ENNReal.ofReal (Real.exp (η * (W ω x (g i) - W ω x (g (i+1))))) ∂P) ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal (hb.trans_eq ?_)
      rw [hη, ← sq_abs η, hη]
  have hsub : {ω | ∃ j ≤ k, c ≤ |W ω x (g 0) - W ω x (g j)|} ⊆
      {ω | ∃ j ≤ k, θ * c ≤ ∑ i ∈ Finset.range j, θ * (W ω x (g i) - W ω x (g (i+1)))} ∪
      {ω | ∃ j ≤ k, θ * c ≤ ∑ i ∈ Finset.range j, -θ * (W ω x (g i) - W ω x (g (i+1)))} := by
    rintro ω ⟨j, hj, hc⟩
    have e (η : ℝ) : ∑ i ∈ Finset.range j, η * (W ω x (g i) - W ω x (g (i+1))) =
        η * (W ω x (g 0) - W ω x (g j)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub' fun i => W ω x (g i)]
    rcases le_abs.mp hc with hc | hc
    · exact Or.inl ⟨j, hj, by rw [e]; gcongr⟩
    · exact Or.inr ⟨j, hj, by rw [e]; nlinarith⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (one θ (abs_of_pos hθ)) (one (-θ) (by rw [abs_neg, abs_of_pos hθ]))).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

/-- The noise of one site moves by more than c during [s,t]. -/
def moved (W : Ω → Noise) (s t : Time) (c : ℝ) (x : ℤ) : Set Ω :=
  {ω | ∃ u ∈ Icc s t, c < |W ω x t - W ω x u|}

/-- A measurable cover of `moved` that reads the noise alone, with the same bound. -/
theorem moved_prob (h : CentredNoise v P N W) {s t : Time} (hst : s ≤ t) (x : ℤ) {θ : ℝ}
    (hθ : 0 < θ) (c : ℝ) :
    ∃ Q : Set Noise, MeasurableSet Q ∧ (∀ᵐ ω ∂P, ω ∈ moved W s t c x → W ω ∈ Q) ∧
      P (W ⁻¹' Q) ≤ ENNReal.ofReal
        (2 * Real.exp (((t : ℝ) - s) * (θ ^ 2 * Real.exp θ / 2) - θ * c)) := by
  let E : ℕ → Set Noise := fun m => {w | ∃ j ≤ 2^m, c ≤ |w x (halves s t m 0) - w x (halves s t m j)|}
  have mE (m) : MeasurableSet (E m) := by
    have hw (u : Time) : Measurable fun w : Noise => w x u :=
      (measurable_pi_apply u).comp (measurable_pi_apply x)
    simp only [E, ofPred_exists, ← exists_prop]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const (continuous_abs.measurable.comp ((hw _).sub (hw _)))
  let U : ℕ → Set Noise := fun l => ⋂ m ≥ l, E m
  have hU : Monotone fun l => W ⁻¹' U l := fun l l' hl ω hω =>
    mem_iInter₂.mpr fun m hm => mem_iInter₂.mp hω m (hl.trans hm)
  refine ⟨⋃ l, U l, MeasurableSet.iUnion fun l => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => mE m, ?_, ?_⟩
  · filter_upwards [h.cadlag] with ω hw
    rintro ⟨u, hu, hc⟩
    obtain ⟨δ, hδ, hr⟩ := right_close (hw x) u (sub_pos.mpr hc)
    have hlim : Tendsto (fun m : ℕ => ((t : ℝ) - s) / 2^m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨l, hl⟩ := eventually_atTop.mp (hlim.eventually (ge_mem_nhds hδ))
    refine mem_iUnion.mpr ⟨l, mem_iInter₂.mpr fun m hm => ?_⟩
    obtain ⟨k, hk, h1, h2⟩ := grid_near hst m hu
    refine ⟨k, hk, ?_⟩
    have h3 := hr _ h1 (h2.trans (by linarith [hl m hm]))
    have h4 := abs_sub_le (W ω x t) (W ω x (halves s t m k)) (W ω x u)
    rw [grid_zero]
    linarith
  · rw [preimage_iUnion, hU.measure_iUnion]
    refine iSup_le fun l => (measure_mono (preimage_mono (iInter₂_subset l le_rfl))).trans ?_
    have := site_grid h (grid_anti s t l) x hθ c (2^l)
    rw [grid_last hst, grid_zero] at this
    simpa [E, grid_zero, preimage] using this

end TetrominoDeposition.Mix
