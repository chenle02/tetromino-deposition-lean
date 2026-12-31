/-
Le Chen. First part: the three heights about zero in the Brownian model from the zero
profile. The raw second moment, the event of no update at the three sites, and the law there.
Book, Chapter 12.
-/
module

public import TetrominoDeposition.Mix.BandClose
public import TetrominoDeposition.Mix.Frac.Noise

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Later.Crossover.RateError

open Graphical (Counts Time)
open Mix (flat rang noiseStep CentredNoise BrownianClocks aboutLine)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Integrals with their values -/

/-- The function f is integrable with integral a. -/
def Mean (P : Measure Ω) (f : Ω → ℝ) (a : ℝ) : Prop := Integrable f P ∧ (∫ ω, f ω ∂P) = a

lemma Mean.add {f g : Ω → ℝ} {a b : ℝ} (hf : Mean P f a) (hg : Mean P g b) :
    Mean P (fun ω => f ω + g ω) (a + b) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

lemma Mean.sub {f g : Ω → ℝ} {a b : ℝ} (hf : Mean P f a) (hg : Mean P g b) :
    Mean P (fun ω => f ω - g ω) (a - b) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

lemma Mean.mul {f : Ω → ℝ} {a : ℝ} (hf : Mean P f a) (c : ℝ) :
    Mean P (fun ω => c * f ω) (c * a) :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩

lemma Mean.const [IsProbabilityMeasure P] (c : ℝ) : Mean P (fun _ => c) c :=
  ⟨integrable_const c, by simp⟩

lemma Mean.le {f g : Ω → ℝ} {a b : ℝ} (hf : Mean P f a) (hg : Mean P g b) (h : f ≤ᵐ[P] g) :
    a ≤ b := by
  rw [← hf.2, ← hg.2]
  exact integral_mono_ae hf.1 hg.1 h

/-! ### The Brownian model -/

variable [IsProbabilityMeasure P] {N : Ω → Counts} {W : Ω → Mix.Noise}

omit [IsProbabilityMeasure P] in
lemma centred (h : BrownianClocks P N W) : CentredNoise (1 - (0 : ℝ) ^ 2) P N W := by
  have := (Mix.Frac.brownian_mix h).toCentredNoise
  simpa using this

/-- The raw second moment is at most (exp(2s) - 1)/2, at every site. -/
lemma second_le (h : BrownianClocks P N W) (x : ℤ) {s : Time} (hs : 0 < s) :
    (∫ ω, flat 0 N W x s ω ^ 2 ∂P) ≤ (Real.exp (2 * s) - 1) / 2 := by
  have hc := centred h
  have key (η : ℝ) (hη : 0 < η) :
      (∫ ω, flat 0 N W x s ω ^ 2 ∂P) ≤ (1 + η) * ((Real.exp (2 * s) - 1) / 2) := by
    obtain ⟨δ, hδ, step⟩ := Mix.step_upper hc le_rfl zero_le_one s hη
    obtain ⟨m, d, hd, hdδ, hm⟩ := Mix.mesh_steps hs hδ
    have main := Mix.iterate_upper (w := fun i k => aboutLine P 0 N W i ((k : Time) * d))
      (δ := d) (c := 1 + η) d.coe_nonneg (by linarith) (fun i => by
        simp only [Nat.cast_zero, zero_mul, aboutLine, sub_zero]
        refine le_of_eq ((integral_congr_ae ?_).trans (integral_zero Ω ℝ))
        filter_upwards [Mix.flat_zero (r := 0) hc.toStickyNoise i] with ω hω
        simp [hω]) m
      (fun i k hk => by
        have := step d hd hdδ ((k : Time) * d) (Mix.step_le hk hm) i
        rwa [← Mix.step_time] at this) m le_rfl x
    have e : ((m : ℝ) * d) = s := by rw [← hm]; push_cast; ring
    rw [e] at main
    simp only [hm, aboutLine, zero_mul, sub_zero] at main
    exact main
  have t : Tendsto (fun η : ℝ => (1 + η) * ((Real.exp (2 * s) - 1) / 2)) (𝓝[>] 0)
      (𝓝 ((1 + 0) * ((Real.exp (2 * s) - 1) / 2))) :=
    ((tendsto_const_nhds.add tendsto_id).mul_const _).mono_left nhdsWithin_le_nhds
  rw [add_zero, one_mul] at t
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact key η hη

/-- One if none of the three sites has a ring by the time s. -/
def still (n : Counts) (s : Time) : ℝ :=
  if n (-1) s = n (-1) 0 ∧ n 0 s = n 0 0 ∧ n 1 s = n 1 0 then 1 else 0

lemma still_meas (s : Time) : Measurable fun n : Counts => still n s := by
  unfold still
  refine Measurable.ite ?_ measurable_const measurable_const
  have e (x : ℤ) : MeasurableSet {n : Counts | n x s = n x 0} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  exact (e (-1)).inter ((e 0).inter (e 1))

lemma still_cases (n : Counts) (s : Time) : still n s = 0 ∨ still n s = 1 := by
  unfold still
  split_ifs <;> simp

lemma still_int (h : BrownianClocks P N W) (s : Time) : Integrable (fun ω => still (N ω) s) P := by
  refine Integrable.of_bound ((still_meas s).comp h.1.1).aestronglyMeasurable 1
    (ae_of_all _ fun ω => ?_)
  rcases still_cases (N ω) s with e | e <;> simp [e]

/-- A union bound over the three sites. -/
lemma still_mean (h : BrownianClocks P N W) (s : Time) :
    1 - 3 * (s : ℝ) ≤ (∫ ω, still (N ω) s ∂P) ∧ (∫ ω, still (N ω) s ∂P) ≤ 1 := by
  have hc := (centred h).toStickyNoise
  have hr (x : ℤ) : Mean P (rang N x 0 s) (1 - Real.exp (-(s : ℝ))) := by
    refine ⟨Integrable.of_bound (Mix.rang_meas hc x 0 s).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_), ?_⟩
    · unfold rang; split_ifs <;> simp
    · have := Mix.rang_mean hc x 0 s
      rwa [zero_add] at this
  have hs : Mean P (fun ω => still (N ω) s) (∫ ω, still (N ω) s ∂P) := ⟨still_int h s, rfl⟩
  have b := (Mix.ring_chance s).2.1
  constructor
  · have := ((Mean.const 1).sub (((hr (-1)).add (hr 0)).add (hr 1))).le hs
      (ae_of_all _ fun ω => by
        dsimp only [still, rang]
        split_ifs <;> first | tauto | norm_num)
    linarith
  · refine hs.le (Mean.const 1) (ae_of_all _ fun ω => ?_)
    rcases still_cases (N ω) s with e | e <;> simp [e]

/-- With no ring at the three sites the heights there are the noise alone. -/
lemma still_flat (h : BrownianClocks P N W) (s : Time) : ∀ᵐ ω ∂P, still (N ω) s = 1 →
    flat 0 N W (-1) s ω = noiseStep W (-1) 0 s ω ∧ flat 0 N W 0 s ω = noiseStep W 0 0 s ω ∧
      flat 0 N W 1 s ω = noiseStep W 1 0 s ω := by
  have hc := (centred h).toStickyNoise
  filter_upwards [(Graphical.depth_and_good hc.clocks).2, hc.cadlag] with ω hn hw e
  have q (x : ℤ) (hx : N ω x s = N ω x 0) : flat 0 N W x s ω = noiseStep W x 0 s ω := by
    obtain ⟨z, -, c, -⟩ := Mix.flow_path hn hw 0 (fun _ => 0) x
    have := c 0 s (zero_le (a := s)) hx.symm
    rwa [z, sub_zero] at this
  unfold still at e
  split_ifs at e with hq
  · exact ⟨q _ hq.1, q _ hq.2.1, q _ hq.2.2⟩
  · norm_num at e

/-! ### The noise at the three sites -/

/-- The noise at the three sites in units of √s, the middle site first. -/
def units (s : Time) (w : Mix.Noise) : ℝ × ℝ × ℝ :=
  ((√(s : ℝ))⁻¹ * (w 0 s - w 0 0), (√(s : ℝ))⁻¹ * (w (-1) s - w (-1) 0),
    (√(s : ℝ))⁻¹ * (w 1 s - w 1 0))

lemma units_meas (s : Time) : Measurable (units s) := by unfold units; fun_prop

/-- Three independent standard normal variables. -/
lemma units_law (h : BrownianClocks P N W) {s : Time} (hs : 0 < s) :
    P.map (fun ω => units s (W ω)) =
      (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  obtain ⟨-, mW, -, hi, hB⟩ := h
  let g : ℤ → (Time → ℝ) → ℝ := fun _ w => (√(s : ℝ))⁻¹ * (w s - w 0)
  let Z : ℤ → Ω → ℝ := fun i ω => (√(s : ℝ))⁻¹ * (W ω i s - W ω i 0)
  have mg : ∀ i, Measurable (g i) := fun i => by fun_prop
  have mZ : ∀ i, Measurable (Z i) := fun i => (mg i).comp mW.eval
  have iZ : iIndepFun Z P := hi.comp g mg
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs
  have law (i : ℤ) : P.map (Z i) = gaussianReal 0 1 := by
    have l : HasLaw (fun ω => W ω i s - W ω i 0) (gaussianReal 0 (nnDist s 0)) P :=
      (hB i).hasLaw_sub s 0
    have := (gaussianReal_const_mul l (√(s : ℝ))⁻¹).map_eq
    rw [mul_zero] at this
    refine this.trans ?_
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mul, coe_nnDist, NNReal.dist_eq]
    simp only [NNReal.coe_mk, NNReal.coe_zero, sub_zero, NNReal.coe_one]
    rw [abs_of_pos hs', inv_pow, Real.sq_sqrt hs'.le, inv_mul_cancel₀ hs'.ne']
  have i1 : IndepFun (Z 0) (fun ω => (Z (-1) ω, Z 1 ω)) P :=
    (iZ.indepFun_prodMk mZ (-1) 1 0 (by norm_num) (by norm_num)).symm
  have i2 : IndepFun (Z (-1)) (Z 1) P := iZ.indepFun (by norm_num)
  calc P.map (fun ω => units s (W ω)) = P.map (fun ω => (Z 0 ω, (Z (-1) ω, Z 1 ω))) := rfl
    _ = (P.map (Z 0)).prod (P.map fun ω => (Z (-1) ω, Z 1 ω)) :=
        i1.map_prod_eq_prod_map_map (mZ 0).aemeasurable ((mZ _).prodMk (mZ _)).aemeasurable
    _ = _ := by
        rw [i2.map_prod_eq_prod_map_map (mZ _).aemeasurable (mZ _).aemeasurable, law, law, law]

/-- The clocks are independent of the noise. -/
lemma still_times (h : BrownianClocks P N W) (s : Time) {K : Mix.Noise → ℝ} (mK : Measurable K)
    {a : ℝ} (hK : Mean P (fun ω => K (W ω)) a) :
    Mean P (fun ω => still (N ω) s * K (W ω)) ((∫ ω, still (N ω) s ∂P) * a) := by
  have i : IndepFun (fun ω => still (N ω) s) (fun ω => K (W ω)) P :=
    h.2.2.1.comp (still_meas s) mK
  refine ⟨i.integrable_mul (still_int h s) hK.1, ?_⟩
  rw [i.integral_fun_mul_eq_mul_integral (still_int h s).aestronglyMeasurable
    hK.1.aestronglyMeasurable, hK.2]

end TetrominoDeposition.Later.Crossover.RateError
