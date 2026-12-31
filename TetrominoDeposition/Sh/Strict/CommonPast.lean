/-
Le Chen. T:sh-order, Q3 (E3 of P:sh-equilibrium). The common past: the bonds of the line of
slope e and of a profile whose law attains e, on the same clocks, come together in every
finite norm and at every bond. The bonds of the attaining law inherit the exponential tail of
the anchors by invariance, so all moments are bounded and convergence in probability suffices.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Strict.CommonNear
public import TetrominoDeposition.Ages.TailMomentPower

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Strict

open Graphical Cell _root_.TetrominoDeposition.Speed Equilibrium

universe u

/-- Exponential tails bound every moment. -/
lemma tail_moment {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {f : Z → ℝ} {C c : ℝ} (hf : AEMeasurable f μ) (hc : 0 < c)
    (ht : ∀ x : ℝ, 2 ≤ x → μ.real {z | x < |f z|} ≤ C * Real.exp (-(c * x))) (k : ℕ) :
    Integrable (fun z => |f z|^k) μ ∧
      ∫ z, |f z|^k ∂μ ≤ Ages.Diagram.tailFactor (2*c) C k * 2^k := by
  refine Ages.Diagram.tail_power (f := fun z => |f z|) (c := 2*c)
    (continuous_abs.measurable.comp_aemeasurable hf) (Eventually.of_forall fun _ => abs_nonneg _)
    (by positivity) two_pos (fun x hx => ?_) k
  refine (ht (x*2) (by linarith)).trans (le_of_eq ?_)
  congr 2
  ring

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {e C c : ℝ} {ν : Measure (Profile ℝ)} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure P] in
lemma run_measurable (hN : Clocks P N) (t : Time) (i : ℤ) :
    Measurable fun z : Profile ℝ × Ω => grad (run 1 (N z.2) full 0 z.1 t) i := by
  have m (y : ℤ) : Measurable fun z : Profile ℝ × Ω => flowOf (N z.2) z.1 t y :=
    (flowAt_measurable pathMaxima t y).comp
      (measurable_fst.prodMk (hN.1.comp measurable_snd))
  exact (m (i+1)).sub (m i)

omit [IsProbabilityMeasure P] in
lemma line_measurable (hN : Clocks P N) (t : Time) (i : ℤ) : Measurable (anchorBond N t e i) := by
  have m (y : ℤ) : Measurable fun ω => flowOf (N ω) (line e) t y :=
    (flowAt_measurable pathMaxima t y).comp (measurable_const.prodMk hN.1)
  exact (m (i+1)).sub (m i)

omit [IsProbabilityMeasure P] in
lemma pastGap_measurable (hN : Clocks P N) (t : Time) (i : ℤ) :
    Measurable (pastGap N e i t : Profile ℝ × Ω → ℝ) :=
  ((line_measurable hN t i).comp measurable_snd).sub (run_measurable hN t i)

omit [IsProbabilityMeasure ν] in
/-- The bond of the evolved profile has the law of the first height. -/
lemma run_law (hν : AnchorAttains.{u} e ν) (hN : Clocks P N) (t : Time) (x : ℝ) :
    (ν.prod P).real {z | x < |grad (run 1 (N z.2) full 0 z.1 t) 0|} = ν.real {p | x < |p 1|} := by
  have h := hν.2.2.2.2.2 Ω P N hN t
  have ms : MeasurableSet {p : Profile ℝ | x < |p 1|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply 1))
  have k := Measure.map_apply_of_aemeasurable h.aemeasurable ms
  rw [h.map_eq] at k
  rw [measureReal_def, measureReal_def, k]
  rfl

/-- **The tail of an attaining law**, from the tail of the anchors. -/
lemma attains_tail (hν : AnchorAttains.{u} e ν) (hN : Clocks P N)
    (hm : ∀ ε : ℝ, 0 < ε → Tendsto (fun t => (ν.prod P).real {z | ε < |pastGap N e 0 t z|})
      atTop (𝓝 0))
    (ht : ∀ (t : Time) (x : ℝ), 1 ≤ x →
      P.real {ω | x < |anchorBond N t e 0 ω|} ≤ C * Real.exp (-(c * x))) {x : ℝ} (hx : 2 ≤ x) :
    ν.real {p | x < |p 1|} ≤ C * Real.exp (-(c/2 * x)) := by
  have k (t : Time) : ν.real {p | x < |p 1|} ≤ C * Real.exp (-(c/2 * x)) +
      (ν.prod P).real {z | x/2 < |pastGap N e 0 t z|} := by
    rw [← run_law hν hN t x]
    have sub : {z : Profile ℝ × Ω | x < |grad (run 1 (N z.2) full 0 z.1 t) 0|} ⊆
        {z | z.2 ∈ {ω | x/2 < |anchorBond N t e 0 ω|}} ∪ {z | x/2 < |pastGap N e 0 t z|} := by
      intro z hz
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hz
      have := abs_sub (anchorBond N t e 0 z.2) (pastGap N e 0 t z)
      rw [show anchorBond N t e 0 z.2 - pastGap N e 0 t z = grad (run 1 (N z.2) full 0 z.1 t) 0 by
        simp only [pastGap]; ring] at this
      linarith [hcon.1, hcon.2]
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    rw [slab_snd]
    refine add_le_add ((ht t (x/2) (by linarith)).trans (le_of_eq ?_)) le_rfl
    congr 2
    ring
  have l := (hm (x/2) (by linarith)).const_add (C * Real.exp (-(c/2 * x)))
  rw [add_zero] at l
  exact ge_of_tendsto' l k

/-- The moments of the difference at bond 0 are bounded and tend to zero. -/
theorem past_moment (hν : AnchorAttains.{u} e ν) (hN : Clocks P N) (hc : 0 < c)
    (hm : ∀ ε : ℝ, 0 < ε → Tendsto (fun t => (ν.prod P).real {z | ε < |pastGap N e 0 t z|})
      atTop (𝓝 0))
    (ht : ∀ (t : Time) (x : ℝ), 1 ≤ x →
      P.real {ω | x < |anchorBond N t e 0 ω|} ≤ C * Real.exp (-(c * x))) (k : ℕ) :
    (∀ t, Integrable (fun z => |pastGap N e 0 t z|^k) (ν.prod P)) ∧
      (1 ≤ k → Tendsto (fun t => ∫ z, |pastGap N e 0 t z|^k ∂ν.prod P) atTop (𝓝 0)) := by
  -- all moments are bounded in the age
  have bound (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, Integrable (fun z => |pastGap N e 0 t z|^n) (ν.prod P) ∧
      ∫ z, |pastGap N e 0 t z|^n ∂ν.prod P ≤ M := by
    let A := Ages.Diagram.tailFactor (2*c) C n * 2^n
    let B := Ages.Diagram.tailFactor (2*(c/2)) C n * 2^n
    have h (t : Time) : Integrable (fun z => |pastGap N e 0 t z|^n) (ν.prod P) ∧
        ∫ z, |pastGap N e 0 t z|^n ∂ν.prod P ≤ 2^(n-1) * (A + B) := by
      obtain ⟨x1, x2⟩ := tail_moment (line_measurable (e := e) hN t 0).aemeasurable hc
        (fun x hx => ht t x (by linarith)) n
      obtain ⟨y1, y2⟩ := tail_moment (μ := ν.prod P) (run_measurable hN t 0).aemeasurable
        (half_pos hc) (fun x hx => (run_law hν hN t x).trans_le (attains_tail hν hN hm ht hx)) n
      have x3 : Integrable (fun z : Profile ℝ × Ω => |anchorBond N t e 0 z.2|^n) (ν.prod P) :=
        x1.comp_snd ν
      have x4 : ∫ z : Profile ℝ × Ω, |anchorBond N t e 0 z.2|^n ∂ν.prod P ≤ A := by
        have k := integral_fun_snd (μ := ν) (ν := P) (fun ω => |anchorBond N t e 0 ω|^n)
        simp only [probReal_univ, one_smul] at k
        exact k.trans_le x2
      have pt (z : Profile ℝ × Ω) : |pastGap N e 0 t z|^n ≤ 2^(n-1) *
          (|anchorBond N t e 0 z.2|^n + |grad (run 1 (N z.2) full 0 z.1 t) 0|^n) :=
        (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) n).trans
          (add_pow_le (abs_nonneg _) (abs_nonneg _) n)
      have i2 := (x3.add y1).const_mul (2^(n-1))
      have i1 : Integrable (fun z => |pastGap N e 0 t z|^n) (ν.prod P) := by
        refine i2.mono' ((continuous_abs.measurable.comp
          (pastGap_measurable hN t 0)).pow_const n).aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact pt z
      refine ⟨i1, (integral_mono i1 i2 pt).trans ?_⟩
      have e1 : ∫ z : Profile ℝ × Ω, 2^(n-1) * (|anchorBond N t e 0 z.2|^n +
          |grad (run 1 (N z.2) full 0 z.1 t) 0|^n) ∂ν.prod P = _ := integral_const_mul _ _
      refine e1.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [integral_add x3 y1]
      exact add_le_add x4 y2
    exact ⟨_, (integral_nonneg fun _ => by positivity).trans (h 0).2, h⟩
  refine ⟨fun t => (bound k).choose_spec.2 t |>.1, fun hk => ?_⟩
  obtain ⟨M, M0, hM⟩ := bound (2*k)
  rw [Metric.tendsto_atTop]
  intro θ hθ
  set ε := min 1 (θ/4) with hε
  have ε0 : 0 < ε := lt_min one_pos (by positivity)
  have ε1 : ε^k ≤ θ/4 := (pow_le_of_le_one ε0.le (min_le_left _ _) (by omega)).trans
    (min_le_right _ _)
  set s := θ / (4*(M+1)) with hs
  have s0 : 0 < s := by positivity
  have sM : s * M ≤ θ/4 := by
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 (hm ε ε0) (s*θ/4) (by positivity)
  refine ⟨T, fun t htT => ?_⟩
  have small := hT t htT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at small
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)]
  obtain ⟨j1, j2⟩ := hM t
  have i1 := ((bound k).choose_spec.2 t).1
  set F : Set (Profile ℝ × Ω) := {z | ε < |pastGap N e 0 t z|} with hF
  have mF : MeasurableSet F := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (pastGap_measurable hN t 0))
  have iF : Integrable (F.indicator fun _ => s⁻¹) (ν.prod P) := (integrable_const _).indicator mF
  have pt (z : Profile ℝ × Ω) : |pastGap N e 0 t z|^k ≤
      (ε^k + s * |pastGap N e 0 t z|^(2*k)) + F.indicator (fun _ => s⁻¹) z := by
    set x := |pastGap N e 0 t z|
    have x0 : 0 ≤ x := abs_nonneg _
    have x2 : x^(2*k) = (x^k)^2 := by rw [mul_comm, pow_mul]
    by_cases hz : z ∈ F
    · rw [indicator_of_mem hz, x2]
      have h1 : s * s⁻¹ = 1 := mul_inv_cancel₀ s0.ne'
      have h2 : 0 ≤ s⁻¹ * (s * x^k - 1)^2 := by positivity
      have h3 : s⁻¹ * (s * x^k - 1)^2 = s * (x^k)^2 - 2 * x^k + s⁻¹ := by
        field_simp
        ring
      have h4 : 0 ≤ x^k := by positivity
      have h5 : 0 < ε^k := by positivity
      linarith
    · rw [indicator_of_notMem hz, add_zero]
      have : x^k ≤ ε^k := pow_le_pow_left₀ x0 (not_lt.1 hz) k
      have : 0 ≤ s * x^(2*k) := by positivity
      linarith
  have i2 : Integrable (fun z => ε^k + s * |pastGap N e 0 t z|^(2*k)) (ν.prod P) :=
    (integrable_const _).add (j1.const_mul s)
  have fin := integral_mono i1 (i2.add iF) pt
  have e1 : ∫ z, ((ε^k + s * |pastGap N e 0 t z|^(2*k)) + F.indicator (fun _ => s⁻¹) z) ∂ν.prod P
      = _ := integral_add i2 iF
  have e2 : ∫ z, (ε^k + s * |pastGap N e 0 t z|^(2*k)) ∂ν.prod P =
      ε^k + s * ∫ z, |pastGap N e 0 t z|^(2*k) ∂ν.prod P := by
    rw [integral_add (integrable_const _) (j1.const_mul s), integral_const_mul]
    simp
  have e3 : ∫ z, F.indicator (fun _ => s⁻¹) z ∂ν.prod P = (ν.prod P).real F * s⁻¹ := by
    rw [integral_indicator mF, setIntegral_const, smul_eq_mul]
  have q1 : s * ∫ z, |pastGap N e 0 t z|^(2*k) ∂ν.prod P ≤ θ/4 :=
    (mul_le_mul_of_nonneg_left j2 s0.le).trans sM
  have q2 : (ν.prod P).real F * s⁻¹ ≤ θ/4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ s0]
    linarith
  have := fin.trans (le_of_eq e1)
  rw [e2, e3] at this
  linarith

/-- The pair of the line and a profile of law ν is stationary. -/
lemma line_pair (hν : AnchorAttains.{u} e ν) :
    JointlyStationary (ν.map fun p : Profile ℝ => (line e, p)) := by
  have mJ : Measurable fun p : Profile ℝ => (line e, p) := measurable_const.prodMk measurable_id
  obtain ⟨-, -, hs, hi, -, -⟩ := hν
  refine ⟨fun d => ?_, ?_, ?_⟩
  · have hsh : Measurable (fun p : Pair => shift d (gradPair p)) :=
      (Measurable.of_eval fun x => measurable_pi_apply (x + d) :
        Measurable (shift d : (ℤ → ℝ × ℝ) → _)).comp gradPair_measurable
    refine ⟨hsh.aemeasurable, ?_⟩
    rw [Measure.map_map hsh mJ, Measure.map_map gradPair_measurable mJ]
    conv_rhs => rw [← (hs d).map_eq]
    have mm : Measurable fun p : Profile ℝ => Ages.repin (shift d p) := (move_continuous d).measurable
    rw [Measure.map_map (gradPair_measurable.comp mJ) mm]
    congr 1
    funext p i
    simp only [Function.comp, gradPair, shift, Ages.repin, grad, line]
    refine Prod.ext ?_ ?_
    · push_cast; ring
    · simp only
      rw [show i + d + 1 = i + 1 + d by ring]
      ring
  · exact (integrable_map_measure ((grad_measurable 0).comp measurable_fst).aestronglyMeasurable
      mJ.aemeasurable).2 (integrable_const (grad (line e) 0))
  · exact (integrable_map_measure ((grad_measurable 0).comp measurable_snd).aestronglyMeasurable
      mJ.aemeasurable).2 ((hi (0+1)).sub (hi 0))

/-- The difference has the same law at every bond. -/
lemma past_site (hν : AnchorAttains.{u} e ν) (hN : Clocks P N) (t : Time) (i : ℤ) :
    IdentDistrib (fun z => |pastGap N e i t z|) (fun z => |pastGap N e 0 t z|)
      (ν.prod P) (ν.prod P) := by
  have mJ : Measurable fun p : Profile ℝ => (line e, p) := measurable_const.prodMk measurable_id
  set ρ := ν.map fun p : Profile ℝ => (line e, p) with hρ
  have hp : ρ.prod P = (ν.prod P).map (fun z : Profile ℝ × Ω => ((line e, z.1), z.2)) := by
    have k := Measure.map_prod_map ν P mJ measurable_id
    rw [Measure.map_id] at k
    exact k
  have mI : Measurable fun z : Profile ℝ × Ω => ((line e, z.1), z.2) :=
    (mJ.comp measurable_fst).prodMk measurable_snd
  have st := line_pair hν
  rw [← hρ] at st
  have mb : Measurable fun q : (ℤ → ℝ × ℝ) × (Counts × Marks) => Equilibrium.bondRead t q.1 q.2 :=
    Equilibrium.bondRead_measurable pathMaxima t
  have law (j : ℤ) : (ν.prod P).map (fun z => |pastGap N e j t z|) =
      ((ρ.prod P).map (shiftedInput N j)).map fun q => Equilibrium.bondRead t q.1 q.2 := by
    have a := AEMeasurable.map_map_of_aemeasurable (μ := ρ.prod P) mb.aemeasurable
      (shiftedInput_measurable hN j)
    have a' : (ρ.prod P).map ((fun q => Equilibrium.bondRead t q.1 q.2) ∘ shiftedInput N j) =
        (ρ.prod P).map (evolvedBond N t j) :=
      Measure.map_congr ((evolvedBond_ae pathMaxima hN t j).mono fun z hz => hz.symm)
    rw [a, a']
    have m := evolvedBond_aemeasurable (ρ := ρ) pathMaxima hN t j
    rw [hp] at m ⊢
    rw [AEMeasurable.map_map_of_aemeasurable m mI.aemeasurable]
    congr 1
    funext z
    simp only [Function.comp, Equilibrium.evolvedBond, bondDiff, pastGap]
    congr 1
    change (flowOf (N z.2) (line e) t (j+1) - flowOf (N z.2) (line e) t j) -
      (flowOf (N z.2) z.1 t (j+1) - flowOf (N z.2) z.1 t j) = _
    ring
  refine ⟨(continuous_abs.measurable.comp (pastGap_measurable hN t i)).aemeasurable,
    (continuous_abs.measurable.comp (pastGap_measurable hN t 0)).aemeasurable, ?_⟩
  rw [law i, law 0, shifted_law hN st i]

/-- **The common past**, in every finite norm and at every bond. -/
theorem past_norm (hν : AnchorAttains.{u} e ν) (hN : Clocks P N) (hc : 0 < c)
    (hm : ∀ ε : ℝ, 0 < ε → Tendsto (fun t => (ν.prod P).real {z | ε < |pastGap N e 0 t z|})
      atTop (𝓝 0))
    (ht : ∀ (t : Time) (x : ℝ), 1 ≤ x →
      P.real {ω | x < |anchorBond N t e 0 ω|} ≤ C * Real.exp (-(c * x)))
    {q : ℝ≥0∞} (hq : q ≠ ∞) (i : ℤ) :
    (∀ t, MemLp (pastGap N e i t) q (ν.prod P)) ∧
      Tendsto (fun t => eLpNorm (pastGap N e i t) q (ν.prod P)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_ge q.toReal
  set n := k + 1 with hn
  have hqn : q ≤ (n : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hk.trans (by rw [hn]; push_cast; linarith))
  have n0 : (n : ℝ≥0∞) ≠ 0 := by simp [hn]
  have n1 : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  obtain ⟨m1, m2⟩ := past_moment hν hN hc hm ht n
  have asm (t : Time) : AEStronglyMeasurable (pastGap N e i t : Profile ℝ × Ω → ℝ) (ν.prod P) :=
    (pastGap_measurable hN t i).aestronglyMeasurable
  have pw : Measurable fun x : ℝ => x^n := measurable_id.pow_const n
  have int (t : Time) : Integrable (fun z => |pastGap N e i t z|^n) (ν.prod P) :=
    ((past_site hν hN t i).comp pw).integrable_iff.2 (m1 t)
  have val (t : Time) : ∫ z, |pastGap N e i t z|^n ∂ν.prod P =
      ∫ z, |pastGap N e 0 t z|^n ∂ν.prod P := ((past_site hν hN t i).comp pw).integral_eq
  have mem (t : Time) : MemLp (pastGap N e i t) n (ν.prod P) := by
    refine (integrable_norm_rpow_iff (asm t) n0 n1).1 ?_
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using int t
  refine ⟨fun t => (mem t).mono_exponent hqn, ?_⟩
  have up (t : Time) : eLpNorm (pastGap N e i t) q (ν.prod P) ≤
      ENNReal.ofReal ((∫ z, |pastGap N e 0 t z|^n ∂ν.prod P)^((n:ℝ)⁻¹)) := by
    refine (eLpNorm_le_eLpNorm_of_exponent_le hqn).trans (le_of_eq ?_)
    rw [(mem t).eLpNorm_eq_integral_rpow_norm n0 n1]
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, val t]
  have l := (m2 (by omega)).rpow_const (p := (n:ℝ)⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (inv_ne_zero (by positivity))] at l
  have l' := ENNReal.tendsto_ofReal l
  rw [ENNReal.ofReal_zero] at l'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l' (fun _ => zero_le) up

end TetrominoDeposition.Sh.Strict
