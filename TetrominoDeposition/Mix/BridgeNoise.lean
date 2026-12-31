/-
Le Chen. Proof of `StickyBridge`, step 1: on the sticky clock the E marks of a diagram are
rate-one clocks and the centred S marks are a noise of variance rate 1 - α.
-/
module

public import TetrominoDeposition.Mix.BridgeTarget
public import TetrominoDeposition.Cell.Edge.Box
public import TetrominoDeposition.Ages.NoisePoisson
public import TetrominoDeposition.Cell.StreamsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.Bridge

open Graphical (Counts Time regular ring)
open Ages (Diagram)

/-- A change of clock carries one-sided neighbourhoods to one-sided neighbourhoods. -/
lemma clock_left (φ : Time ≃o Time) (t : Time) : Tendsto φ (𝓝[<] t) (𝓝[<] (φ t)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((φ.continuous.tendsto t).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ h => φ.lt_iff_lt.mpr h)

lemma clock_right (φ : Time ≃o Time) (t : Time) : Tendsto φ (𝓝[>] t) (𝓝[>] (φ t)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((φ.continuous.tendsto t).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ h => φ.lt_iff_lt.mpr h)

lemma clock_cadlag {A : Type*} [TopologicalSpace A] {f : Time → A} (h : IsCadlag f)
    (φ : Time ≃o Time) : IsCadlag fun t => f (φ t) := by
  refine ⟨fun t => (h.isRightContinuous (φ t)).tendsto.comp (clock_right φ t), fun t => ?_⟩
  obtain ⟨l,hl⟩ := h.tendsto_nhdsLT (φ t)
  exact ⟨l,hl.comp (clock_left φ t)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Positive fractions: M counts the S marks, at rate (1-α)/α on the sticky clock, and the
noise is √α times the centred count. -/
theorem poisson_noise {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) {l : ℝ≥0} (hl : (l : ℝ) = (1 - α) / α)
    {N M : Ω → Counts} (hN : RateOne P N) (hM : Measurable M) (hi : IndepFun N M P)
    (hs : iIndepFun (fun i ω => M ω i) P)
    (hp : ∀ᵐ ω ∂P, ∀ i, Monotone (M ω i) ∧ IsCadlag (M ω i))
    (hinc : ∀ i, HasIndepIncrements (fun t ω => M ω i t) P)
    (hlaw : ∀ i, ∀ s t : ℝ≥0, s ≤ t →
      HasLaw (fun ω => M ω i t - M ω i s) (poissonMeasure (l * (t - s))) P) :
    StickyNoise P N (fun ω i t => √α * ((M ω i t : ℝ) - l * t)) := by
  let g : (Time → ℕ) → Time → ℝ := fun m t => √α * ((m t : ℝ) - l * t)
  have hg : Measurable g := by
    refine Measurable.of_eval fun t => ?_
    have h : Measurable fun m : Time → ℕ => (m t : ℝ) :=
      (measurable_of_countable fun n : ℕ => (n : ℝ)).comp (measurable_pi_apply t)
    exact (h.sub_const _).const_mul _
  have hcast {ω i} {s t : Time} (h : Monotone (M ω i)) (hst : s ≤ t) :
      √α * ((M ω i t : ℝ) - l * t) - √α * ((M ω i s : ℝ) - l * s) =
        √α * (((M ω i t - M ω i s : ℕ) : ℝ) - l * (t - s)) := by
    rw [Nat.cast_sub (h hst)]; ring
  refine ⟨hN, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.of_eval fun i => hg.comp ((measurable_pi_apply i).comp hM)
  · exact hi.comp measurable_id
      (Measurable.of_eval fun i => hg.comp (measurable_pi_apply i) :
        Measurable fun (m : Counts) i => g (m i))
  · exact hs.comp (fun _ => g) fun _ => hg
  · filter_upwards [hp] with ω h i
    have h₁ : IsCadlag (fun t : Time => (M ω i t : ℝ)) :=
      (h i).2.continuous_comp (g := fun n : ℕ => (n : ℝ)) continuous_of_discreteTopology
    have h₂ : IsCadlag (fun t : Time => (l : ℝ) * t) :=
      (continuous_const.mul NNReal.continuous_coe).isCadlag
    exact (h₁.continuous_comp₂ h₂ (φ := fun x y => √α * (x - y)) (by fun_prop))
  · intro i n t ht
    refine ((hinc i n t ht).comp
      (fun j k => √α * ((k : ℝ) - l * (t j.succ - t j.castSucc)))
      fun _ => measurable_of_countable _).congr fun j => ?_
    filter_upwards [hp] with ω h
    exact (hcast (h i).1 (ht (Fin.castSucc_lt_succ).le)).symm
  · intro i s t hst θ hθ
    have hd : ((t - s : ℝ≥0) : ℝ) = t - s := NNReal.coe_sub hst
    have h₀ : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    have he : (fun ω => Real.exp (θ * (√α * ((M ω i t : ℝ) - l * t) -
        √α * ((M ω i s : ℝ) - l * s)))) =ᵐ[P] fun ω =>
        Real.exp (-(θ * √α) * (l * (t - s))) *
          Real.exp (θ * √α * ((M ω i t - M ω i s : ℕ) : ℝ)) := by
      filter_upwards [hp] with ω h
      rw [hcast (h i).1 hst, ← Real.exp_add]; ring_nf
    have hl' := hlaw i s t hst
    have hI := Cell.Edge.integrable_poisson_exp (l * (t - s)) (θ * √α)
    have hv := Cell.Edge.integral_poisson_exp (l * (t - s)) (θ * √α)
    rw [← hl'.map_eq] at hI hv
    rw [integral_map hl'.aemeasurable (measurable_of_countable _).aestronglyMeasurable] at hv
    refine ⟨((hI.comp_aemeasurable hl'.aemeasurable).const_mul _).congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_const_mul, hv, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [NNReal.coe_mul, hd]
    have hα' : √α ≤ 1 := Real.sqrt_le_one.mpr hα₁
    have hx : |θ * √α| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg α)]
      exact (mul_le_mul hθ hα' (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hb := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
    rw [mul_pow, Real.sq_sqrt hα.le] at hb
    have hla : (l : ℝ) * α ≤ 1 := by rw [hl, div_mul_cancel₀ _ hα.ne']; linarith
    have hl₀ : (0 : ℝ) ≤ l * (t - s) := mul_nonneg l.2 h₀
    have he₁ : 1 ≤ Real.exp 1 / 2 := by linarith [Real.add_one_le_exp 1]
    calc _ = (l * ((t : ℝ) - s)) * (Real.exp (θ * √α) - 1 - θ * √α) := by ring
      _ ≤ (l * ((t : ℝ) - s)) * (θ ^ 2 * α) := mul_le_mul_of_nonneg_left hb hl₀
      _ = (l * α) * (θ ^ 2 * ((t : ℝ) - s)) := by ring
      _ ≤ 1 * (θ ^ 2 * ((t : ℝ) - s)) := mul_le_mul_of_nonneg_right hla (by positivity)
      _ ≤ (Real.exp 1 / 2) * (θ ^ 2 * ((t : ℝ) - s)) :=
        mul_le_mul_of_nonneg_right he₁ (by positivity)
      _ = _ := by ring

/-- e^x - 1 - x ≤ x² e^|x| / 2, "Taylor's inequality" of the book. -/
lemma exp_taylor (x : ℝ) : Real.exp x - 1 - x ≤ x ^ 2 * Real.exp |x| / 2 := by
  have he (y : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
    simpa using (hasDerivAt_neg y).exp
  have hq (y : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by
    simpa using (hasDerivAt_pow 2 y).div_const 2
  rcases le_total 0 x with hx | hx
  · have hm : Monotone fun y : ℝ => y ^ 2 / 2 + (1 + y) * Real.exp (-y) := by
      refine monotone_of_hasDerivAt_nonneg (f' := fun y => y * (1 - Real.exp (-y)))
        (fun y => ?_) fun y => ?_
      · exact ((hq y).add (((hasDerivAt_id y).const_add 1).mul (he y))).congr_deriv
          (by simp only [id]; ring)
      · change 0 ≤ y * (1 - Real.exp (-y))
        rcases le_total 0 y with h | h
        · exact mul_nonneg h (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
        · exact mul_nonneg_of_nonpos_of_nonpos h
            (sub_nonpos.mpr (Real.one_le_exp (by linarith)))
    have h := hm hx
    norm_num at h
    have h1 := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    rw [abs_of_nonneg hx]
    linear_combination h1 + (1 + x) * h2
  · have hm : Monotone fun y : ℝ => y ^ 2 / 2 - y - Real.exp (-y) := by
      refine monotone_of_hasDerivAt_nonneg (f' := fun y => y - 1 + Real.exp (-y))
        (fun y => ?_) fun y => ?_
      · exact (((hq y).sub (hasDerivAt_id y)).sub (he y)).congr_deriv (by ring)
      · change 0 ≤ y - 1 + Real.exp (-y)
        linarith [Real.add_one_le_exp (-y)]
    have h := hm (neg_nonneg.mpr hx)
    norm_num at h
    have := mul_le_mul_of_nonneg_left (Real.one_le_exp (abs_nonneg x)) (sq_nonneg x)
    linarith

/-- Positive fractions, variance rate 1 - α. The hypothesis `StickyNoise` is `poisson_noise`. -/
theorem poisson_centred [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) {l : ℝ≥0}
    (hl : (l : ℝ) = (1 - α) / α) {N M : Ω → Counts}
    (h : StickyNoise P N (fun ω i t => √α * ((M ω i t : ℝ) - l * t)))
    (hp : ∀ᵐ ω ∂P, ∀ i, Monotone (M ω i))
    (hlaw : ∀ i, ∀ s t : ℝ≥0, s ≤ t →
      HasLaw (fun ω => M ω i t - M ω i s) (poissonMeasure (l * (t - s))) P) :
    CentredNoise (1 - α) P N (fun ω i t => √α * ((M ω i t : ℝ) - l * t)) := by
  have hd {s t : Time} (hst : s ≤ t) : ((l * (t - s) : ℝ≥0) : ℝ) = l * ((t : ℝ) - s) := by
    rw [NNReal.coe_mul, NNReal.coe_sub hst]
  have hc (i : ℤ) {s t : Time} (hst : s ≤ t) :
      (fun ω => √α * ((M ω i t : ℝ) - l * t) - √α * ((M ω i s : ℝ) - l * s)) =ᵐ[P]
        fun ω => √α * (((M ω i t - M ω i s : ℕ) : ℝ) - (l * (t - s) : ℝ≥0)) := by
    filter_upwards [hp] with ω h
    rw [Nat.cast_sub (h i hst), hd hst]; ring
  have hla : (l : ℝ) * α = 1 - α := by rw [hl, div_mul_cancel₀ _ hα.ne']
  refine { h with square := ?_, mean := ?_, second := ?_, moments := ?_ }
  · intro i s t hst
    obtain ⟨h1, -, h2, -⟩ := Ages.Noise.poisson_centred (hlaw i s t hst)
    exact (((memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr h2).const_mul
      (√α)).ae_eq (hc i hst).symm
  · intro i s t hst
    obtain ⟨-, h1, -, -⟩ := Ages.Noise.poisson_centred (hlaw i s t hst)
    rw [integral_congr_ae (hc i hst), integral_const_mul, h1, mul_zero]
  · intro i s t hst
    obtain ⟨-, -, -, h1⟩ := Ages.Noise.poisson_centred (hlaw i s t hst)
    have he : (fun ω => (√α * ((M ω i t : ℝ) - l * t) - √α * ((M ω i s : ℝ) - l * s)) ^ 2) =ᵐ[P]
        fun ω => √α ^ 2 * (((M ω i t - M ω i s : ℕ) : ℝ) - (l * (t - s) : ℝ≥0)) ^ 2 := by
      filter_upwards [hc i hst] with ω h
      rw [h, mul_pow]
    rw [integral_congr_ae he, integral_const_mul, h1, hd hst, Real.sq_sqrt hα.le, ← hla]
    ring
  · intro i s t hst θ
    have he : (fun ω => Real.exp (θ * (√α * ((M ω i t : ℝ) - l * t) -
        √α * ((M ω i s : ℝ) - l * s)))) =ᵐ[P] fun ω =>
        Real.exp (-(θ * √α) * (l * (t - s) : ℝ≥0)) *
          Real.exp (θ * √α * ((M ω i t - M ω i s : ℕ) : ℝ)) := by
      filter_upwards [hc i hst] with ω h
      rw [h, ← Real.exp_add]; ring_nf
    have hl' := hlaw i s t hst
    have hI := Cell.Edge.integrable_poisson_exp (l * (t - s)) (θ * √α)
    have hv := Cell.Edge.integral_poisson_exp (l * (t - s)) (θ * √α)
    rw [← hl'.map_eq] at hI hv
    rw [integral_map hl'.aemeasurable (measurable_of_countable _).aestronglyMeasurable] at hv
    refine ⟨((hI.comp_aemeasurable hl'.aemeasurable).const_mul _).congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_const_mul, hv, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₀ : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    have hx : |θ * √α| ≤ |θ| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg α)]
      exact mul_le_of_le_one_right (abs_nonneg θ) (Real.sqrt_le_one.mpr hα₁)
    have hb := (exp_taylor (θ * √α)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (sq_nonneg _)) zero_le_two)
    rw [mul_pow, Real.sq_sqrt hα.le] at hb
    have hl₀ : (0 : ℝ) ≤ l * (t - s) := mul_nonneg l.2 h₀
    rw [hd hst]
    calc _ = (l * ((t : ℝ) - s)) * (Real.exp (θ * √α) - 1 - θ * √α) := by ring
      _ ≤ (l * ((t : ℝ) - s)) * (θ ^ 2 * α * Real.exp |θ| / 2) :=
        mul_le_mul_of_nonneg_left hb hl₀
      _ = (l * α) * (((t : ℝ) - s) * (θ ^ 2 * Real.exp |θ| / 2)) := by ring
      _ ≤ 1 * (((t : ℝ) - s) * (θ ^ 2 * Real.exp |θ| / 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := one_mul _

/-! ### The streams of a diagram -/

variable (X : Diagram Ω)

/-- The sticky clock as an order isomorphism of the half line. -/
def clock : Time ≃o Time :=
  OrderIso.mulRight₀ (Cell.fraction X.α)⁻¹ (inv_pos.mpr (NNReal.coe_pos.mp X.pos))

lemma clock_eq (s : Time) : X.physical s = clock X s := by
  apply NNReal.coe_injective
  refine (Real.coe_toNNReal _ (div_nonneg s.2 X.pos.le)).trans ?_
  change (s : ℝ) / X.α = ((s * (Cell.fraction X.α)⁻¹ : ℝ≥0) : ℝ)
  rw [NNReal.coe_mul, NNReal.coe_inv]
  rfl

lemma clock_coe (s : Time) : (clock X s : ℝ) = s / X.α := by
  rw [← clock_eq]
  exact Real.coe_toNNReal _ (div_nonneg s.2 X.pos.le)

/-- The rate of the S marks on the sticky clock. -/
def rate : ℝ≥0 := (1 - Cell.fraction X.α) * (Cell.fraction X.α)⁻¹

lemma rate_coe : (rate X : ℝ) = (1 - X.α) / X.α := by
  have h : Cell.fraction X.α ≤ 1 := NNReal.coe_le_coe.mp X.α.2.2
  rw [rate, NNReal.coe_mul, NNReal.coe_sub h, NNReal.coe_inv]
  rfl

lemma clock_sub (s t : Time) :
    clock X t - clock X s = (t - s) * (Cell.fraction X.α)⁻¹ :=
  (tsub_mul _ _ _).symm

/-- The marks of one colour on the sticky clock. -/
def tick (e : Bool) (ω : Ω) : Counts :=
  fun i s => Cell.stream e (X.N ω) (X.B ω) i (clock X s)

lemma tick_paths : ∀ᵐ ω ∂X.law, ∀ e i, tick X e ω i 0 = 0 ∧ Monotone (tick X e ω i) ∧
    IsCadlag (tick X e ω i) := by
  obtain ⟨-,-,-,-,h,-⟩ := Cell.independentStreams.2 X.α Ω X.law X.N X.B X.clocks
  filter_upwards [h] with ω hω e i
  obtain ⟨h0,hm,hc,-⟩ := hω.2 e i
  refine ⟨?_,hm.comp (clock X).monotone,clock_cadlag hc _⟩
  change Cell.stream e _ _ i (clock X 0) = 0
  rw [show clock X 0 = 0 from (clock X).map_bot]
  exact h0

/-- The first clause of the bridge. -/
theorem noise_law : CentredNoise (1 - X.α) X.law (eClocks X) (sNoise X) := by
  obtain ⟨hm,hi,hs,hl,-,-⟩ := Cell.independentStreams.2 X.α Ω X.law X.N X.B X.clocks
  have hp := tick_paths X
  have hE : eClocks X = tick X true := by
    funext ω i s
    exact congrArg _ (clock_eq X s)
  have hW : sNoise X = fun ω i t => √X.α * ((tick X false ω i t : ℝ) - rate X * t) := by
    funext ω i s
    rw [rate_coe]
    simp only [sNoise, clock_eq]
    unfold Diagram.drift Diagram.d tick
    ring
  let g : (Time → ℕ) → Time → ℕ := fun f s => f (clock X s)
  have hg : Measurable g := Measurable.of_eval fun s => measurable_pi_apply _
  have ht (e : Bool) (i : ℤ) : Measurable fun ω => tick X e ω i := hg.comp (hm (i,e))
  have hlaw (e : Bool) (i : ℤ) (s t : Time) (hst : s ≤ t) :
      HasLaw (fun ω => tick X e ω i t - tick X e ω i s)
        (poissonMeasure (Cell.intensity X.α e * (clock X t - clock X s))) X.law :=
    hl (i,e) _ _ ((clock X).monotone hst)
  have hsite (e : Bool) : iIndepFun (fun i ω => tick X e ω i) X.law :=
    (hi.precomp (g := fun i : ℤ => (i,e)) fun _ _ h => (Prod.mk.inj h).1).comp
      (fun _ => g) fun _ => hg
  have hinc (e : Bool) (i : ℤ) : HasIndepIncrements (fun t ω => tick X e ω i t) X.law :=
    fun n t ht => hs (i,e) n (fun k => clock X (t k)) ((clock X).monotone.comp ht)
  have h0 : (Cell.fraction X.α : ℝ≥0) ≠ 0 := fun h => X.pos.ne' (congrArg NNReal.toReal h)
  have hR : RateOne X.law (tick X true) := by
    refine ⟨Measurable.of_eval (ht true),?_,hsite true,hinc true,fun i s t hst => ?_⟩
    · filter_upwards [hp] with ω h i
      exact h true i
    · have h := hlaw true i s t hst
      rwa [clock_sub X s t, show Cell.intensity X.α true = Cell.fraction X.α from rfl,
        mul_comm (t-s), mul_inv_cancel_left₀ h0] at h
  have hI : IndepFun (tick X true) (tick X false) X.law := by
    let S : Set (ℤ × Bool) := {p | p.2 = true}
    have h := hi.indepFun_set S Sᶜ disjoint_compl_right hm
    exact h.comp (φ := fun z i => g (z ⟨(i,true),rfl⟩))
      (ψ := fun z i => g (z ⟨(i,false),by simp [S]⟩))
      (Measurable.of_eval fun i => hg.comp (measurable_pi_apply _))
      (Measurable.of_eval fun i => hg.comp (measurable_pi_apply _))
  have hrate (i : ℤ) (s t : ℝ≥0) (hst : s ≤ t) :
      HasLaw (fun ω => tick X false ω i t - tick X false ω i s)
        (poissonMeasure (rate X * (t - s))) X.law := by
    have h := hlaw false i s t hst
    rwa [clock_sub X s t, show Cell.intensity X.α false = 1 - Cell.fraction X.α from rfl,
      mul_comm (t-s), ← mul_assoc] at h
  rw [hE,hW]
  refine poisson_centred X.pos X.α.2.2 (rate_coe X) ?_ ?_ hrate
  · refine poisson_noise X.pos X.α.2.2 (rate_coe X) hR (Measurable.of_eval (ht false)) hI
      (hsite false) ?_ (hinc false) hrate
    filter_upwards [hp] with ω h i
    exact (h false i).2
  · filter_upwards [hp] with ω h i
    exact (h false i).2.1

end TetrominoDeposition.Mix.Bridge
