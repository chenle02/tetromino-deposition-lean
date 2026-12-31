/-
Le Chen. T:goe-flat, L:goe-compact, step 3 and the target: the bound and the modulus at actual cuts
pass to the interpolation, the laws are tight, and the two fields are uniformly close. Book, Chapter
18.
-/
module

public import TetrominoDeposition.Goe.CompactGrid
import TetrominoDeposition.Goe.CompactSlab
import TetrominoDeposition.Goe.CompactBox
import TetrominoDeposition.Goe.CompactRead
import TetrominoDeposition.Goe.CompactTight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe

open Cell (AxisZ)

universe u

/-! ### One realization -/

/-- The integer points used at a point of the box lie in a slightly larger box. -/
lemma vertex_box {n M η : ℝ} (hn : 1 ≤ n) (hη : 4 ≤ n * η) {z : Fin 4 → ℝ}
    (hz : z ∈ spaceTimeBox M η) (e : Fin 4 → Bool) :
    latticePoint n (vertex (physicalPoint n z) e 0 / n) (vertex (physicalPoint n z) e 2 / n)
      (vertex (physicalPoint n z) e 1) (vertex (physicalPoint n z) e 3) ∈
        spaceTimeBox (M + 1) (η / 2) := by
  have n0 : 0 < n := by linarith
  have q : 1 ≤ n ^ (2 / 3 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have near (m x : ℝ) (k : ℤ) (hm : 1 ≤ m) (h : |m * x - k| ≤ 1) : |x - k / m| ≤ 1 / m := by
    have m0 : 0 < m := by linarith
    rw [show x - k / m = (m * x - k) / m by field_simp, abs_div, abs_of_pos m0]
    exact div_le_div_of_nonneg_right h m0.le
  have big (m x : ℝ) (k : ℤ) (hm : 1 ≤ m) (h : |m * x - k| ≤ 1) (hx : |x| ≤ M) :
      |(k : ℝ) / m| ≤ M + 1 := by
    have h1 := near m x k hm h
    have h2 : 1 / m ≤ 1 := (div_le_one (by linarith)).2 hm
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, hx.1, hx.2]
  have v (a : Fin 4) := vertex_near (physicalPoint n z) e a
  have t0 := near n (z 0) _ hn (v 0)
  have t2 := near n (z 2) _ hn (v 2)
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases a
    · exact big n (z 0) _ hn (v 0) (hz.1 0)
    · exact big _ (z 1) _ q (v 1) (hz.1 1)
    · exact big n (z 2) _ hn (v 2) (hz.1 2)
    · exact big _ (z 3) _ q (v 3) (hz.1 3)
  · change η / 2 ≤ (vertex (physicalPoint n z) e 2 : ℝ) / n - vertex (physicalPoint n z) e 0 / n
    have h1 : 1 / n ≤ η / 4 := by rw [div_le_iff₀ n0]; linarith
    have := hz.2
    rw [abs_le] at t0 t2
    linarith [t0.1, t0.2, t2.1, t2.2]

variable {X : AxisZ} {c n M η δ A r : ℝ}

lemma field_bounded (hn : 1 ≤ n) (hη : 4 ≤ n * η) (h : BoxBounded X c n (M + 1) (η / 2) A)
    {z : Fin 4 → ℝ} (hz : z ∈ spaceTimeBox M η) : |rescaledField X c n z| ≤ A := by
  have := convex_close (J := Unit) (w' := fun _ => 1) (g := fun _ => 0) (A := A)
    (vertexWeight_nonneg (physicalPoint n z)) (by simp) (vertexWeight_sum _) (by simp)
    (f := fun e => gridValue X c n (vertex (physicalPoint n z) e)) fun e _ => by
      rw [sub_zero]; exact (h _ _ _ _ (vertex_box hn hη hz e)).2
  rw [rescaledField_convex X c (by linarith)]
  simpa using this

/-- Two integer points near two close points are close. -/
lemma near_grid {m x y ρ : ℝ} {k l : ℤ} (hm : 0 < m) (h1 : |m * x - k| ≤ 1)
    (h2 : |m * y - l| ≤ 1) (h : |x - y| ≤ ρ / 2) (hρ : 4 ≤ ρ * m) : |(k : ℝ) - l| ≤ ρ * m := by
  have h3 : |m * x - m * y| ≤ ρ * m / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hm]
    have := mul_le_mul_of_nonneg_left h hm.le
    linarith
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma near_time {x y : ℝ} {k l : ℤ} (hn : 0 < n) (h1 : |n * x - k| ≤ 1)
    (h2 : |n * y - l| ≤ 1) (h : |x - y| ≤ δ / 2) (hδ : 4 ≤ δ * n) :
    |(k : ℝ) / n - l / n| ≤ δ := by
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  exact near_grid hn h1 h2 h hδ

lemma step_le (h0 : 0 < δ) (h1 : δ ≤ 1) : δ ≤ δ ^ (2 / 3 : ℝ) := by
  have := Real.rpow_le_rpow_of_exponent_ge h0 h1 (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  rwa [Real.rpow_one] at this

lemma field_modulus (hn : 1 ≤ n) (hη : 4 ≤ n * η) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h4 : 4 ≤ δ * n) (h5 : 4 ≤ δ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ))
    (h : BoxModulus X c n (M + 1) (η / 2) δ r) {z w : Fin 4 → ℝ} (hz : z ∈ spaceTimeBox M η)
    (hw : w ∈ spaceTimeBox M η) (hd : ∀ a, |z a - w a| ≤ δ / 2) :
    |rescaledField X c n z - rescaledField X c n w| ≤ r := by
  have n0 : 0 < n := by linarith
  have q0 : 0 < n ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos n0 _
  have hs := step_le hδ hδ1
  rw [rescaledField_convex X c n0, rescaledField_convex X c n0]
  refine convex_close (vertexWeight_nonneg _) (vertexWeight_nonneg _) (vertexWeight_sum _)
    (vertexWeight_sum _) fun e e' => ?_
  have v (a : Fin 4) := vertex_near (physicalPoint n z) e a
  have v' (a : Fin 4) := vertex_near (physicalPoint n w) e' a
  exact h _ _ _ _ _ _ _ _ (vertex_box hn hη hz e) (vertex_box hn hη hw e')
    (near_time (x := z 0) (y := w 0) n0 (v 0) (v' 0) (hd 0) h4)
    (near_time (x := z 2) (y := w 2) n0 (v 2) (v' 2) (hd 2) h4)
    (near_grid (x := z 1) (y := w 1) q0 (v 1) (v' 1) ((hd 1).trans (by linarith)) h5)
    (near_grid (x := z 3) (y := w 3) q0 (v 3) (v' 3) ((hd 3).trans (by linarith)) h5)

/-- At an actual point the reward and the interpolation are close. -/
lemma field_near (hn : 1 ≤ n) (hη : 4 ≤ n * η) (hη0 : 0 < η)
    (h4 : 4 ≤ δ * n) (h5 : 4 ≤ δ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ))
    (h : BoxModulus X c n (M + 1) (η / 2) δ r) {s t : ℝ} {i j : ℤ}
    (hz : latticePoint n s t i j ∈ spaceTimeBox M η) :
    |rescaledReward X c n s t i j - rescaledField X c n (latticePoint n s t i j)| ≤ r := by
  have n0 : 0 < n := by linarith
  have q0 : 0 < n ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos n0 _
  have hz' : latticePoint n s t i j ∈ spaceTimeBox (M + 1) (η / 2) :=
    ⟨fun a => (hz.1 a).trans (by linarith), by linarith [hz.2]⟩
  have key := convex_close (I := Unit) (w := fun _ => 1)
    (f := fun _ => rescaledReward X c n s t i j) (A := r) (by simp)
    (vertexWeight_nonneg (physicalPoint n (latticePoint n s t i j))) (by simp)
    (vertexWeight_sum _)
    (g := fun e => gridValue X c n (vertex (physicalPoint n (latticePoint n s t i j)) e))
    fun _ e => by
      have v (a : Fin 4) := vertex_near (physicalPoint n (latticePoint n s t i j)) e a
      have tm (x : ℝ) (k : ℤ) (hx : |n * x - k| ≤ 1) : |x - k / n| ≤ δ := by
        rw [show x - k / n = (n * x - k) / n by field_simp, abs_div, abs_of_pos n0,
          div_le_iff₀ n0]
        linarith
      have st (x k : ℤ) (hx : |n ^ (2 / 3 : ℝ) * (x / n ^ (2 / 3 : ℝ)) - k| ≤ 1) :
          |(x : ℝ) - k| ≤ δ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) := by
        rw [mul_div_cancel₀ _ q0.ne'] at hx
        linarith
      exact h _ _ _ _ _ _ _ _ hz' (vertex_box hn hη hz e) (tm s _ (v 0)) (tm t _ (v 2))
        (st i _ (v 1)) (st j _ (v 3))
  rw [rescaledField_convex X c n0]
  simpa using key

/-! ### The small step -/

lemma step_small (C u : ℝ) (k : ℕ) :
    Tendsto (fun δ : ℝ => C * δ ^ (1 / 3 : ℝ) * (u + Real.log (2 + 1 / δ)) ^ k) (𝓝[>] 0)
      (𝓝 0) := by
  have lim : Tendsto (fun δ : ℝ => Real.exp u * (2 + 1 / δ)) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop (Real.exp_pos u) (tendsto_atTop_add_const_left _ _ ?_)
    exact (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).congr fun x => (one_div x).symm
  have h1 := ((isLittleO_log_rpow_rpow_atTop (s := 1 / 3) (k : ℝ)
    (by norm_num)).tendsto_div_nhds_zero).comp lim
  have h2 : Tendsto (fun δ : ℝ => C * (Real.exp u * (2 * δ + 1)) ^ (1 / 3 : ℝ)) (𝓝[>] 0)
      (𝓝 (C * (Real.exp u * (2 * 0 + 1)) ^ (1 / 3 : ℝ))) := by
    have : Continuous fun δ : ℝ => C * (Real.exp u * (2 * δ + 1)) ^ (1 / 3 : ℝ) := by
      refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ => .inr ?_)
      norm_num
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 := h2.mul h1
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have d0 : 0 < δ := hδ
  have y0 : 0 < 2 + 1 / δ := by positivity
  have w0 : 0 < Real.exp u * (2 + 1 / δ) := by positivity
  have p0 : (Real.exp u * (2 + 1 / δ)) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos w0 _).ne'
  have e1 : Real.exp u * (2 * δ + 1) = δ * (Real.exp u * (2 + 1 / δ)) := by field_simp
  simp only [Function.comp_apply]
  rw [Real.rpow_natCast, Real.log_mul (Real.exp_pos u).ne' y0.ne', Real.log_exp, e1,
    Real.mul_rpow d0.le w0.le]
  field_simp

/-! ### The event -/

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → ℤ → ℝ≥0 → ℕ} {B : Ω → ℤ × ℕ → Bool}

/-- With probability near one there are one bound and one modulus at a prescribed level. -/
lemma good_event (h : BoxControl P N B c) (hM : 1 ≤ M) (hη : 0 < η) (hη1 : η ≤ 1)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hr : 0 < r) :
    ∃ A δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℝ in atTop, (P.prod P)
      {ω | ¬ (BoxBounded (wholeAxis N B ω) c n M η A ∧
        BoxModulus (wholeAxis N B ω) c n M η δ r)} ≤ ε := by
  obtain ⟨C, k, hC, h⟩ := h M η hM hη hη1
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    obtain ⟨e, he0, he⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    exact ⟨e, by exact_mod_cast he0, by rw [ENNReal.ofReal_coe_nnreal]; exact he.le⟩
  have lim : Tendsto (fun u : ℝ => C * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
  obtain ⟨u, hu, hu1⟩ := ((lim.eventually_le_const he0).and (eventually_ge_atTop 1)).exists
  obtain ⟨δ, hδ, hδ0, hδη⟩ := (((step_small C u k).eventually_le_const hr).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < η / 12 by positivity))).exists
  refine ⟨C * (1 + u) ^ k, δ, hδ0, by linarith, ?_⟩
  filter_upwards [h u hu1 δ hδ0 hδη] with n hn
  refine le_trans ?_ he
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal he0.le]
  refine le_trans ?_ (hn.trans hu)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro ω hω hg
  refine hω ⟨hg.1, ?_⟩
  exact fun s t s' t' i j i' j' h1 h2 h3 h4 h5 h6 =>
    (hg.2 s t s' t' i j i' j' h1 h2 h3 h4 h5 h6).trans hδ

/-- The thresholds for n. -/
lemma large (hη : 0 < η) (hδ : 0 < δ) : ∀ᶠ n : ℝ in atTop, 1 ≤ n ∧ 4 ≤ n * η ∧ 4 ≤ δ * n ∧
    4 ≤ δ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) := by
  have h1 : Tendsto (fun n : ℝ => n * η) atTop atTop := tendsto_id.atTop_mul_const hη
  have h2 : Tendsto (fun n : ℝ => δ * n) atTop atTop := tendsto_id.const_mul_atTop hδ
  have h3 : Tendsto (fun n : ℝ => δ ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (Real.rpow_pos_of_pos hδ _)
  exact (eventually_ge_atTop 1).and ((h1.eventually_ge_atTop 4).and
    ((h2.eventually_ge_atTop 4).and (h3.eventually_ge_atTop 4)))

lemma field_close (h : BoxControl P N B c) (hM : 1 ≤ M) (hη : 0 < η) (hη1 : η ≤ 1) :
    FieldClose P N B c M η := by
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  obtain ⟨A, δ, hδ, -, hev⟩ := good_event h (show 1 ≤ M + 1 by linarith)
    (half_pos hη) (by linarith) he hε
  filter_upwards [hev, large hη hδ] with n hn ⟨n1, n2, n3, n4⟩
  refine le_trans (measure_mono ?_) hn
  intro ω hω hg
  obtain ⟨s, t, i, j, hz, hbad⟩ := hω
  rcases hbad with hbad | hbad
  · exact hbad (hg.1 s t i j ⟨fun a => (hz.1 a).trans (by linarith), by linarith [hz.2]⟩).1
  · exact absurd (field_near n1 n2 hη n3 n4 hg.2 hz) (not_le.2 hbad)

lemma isCompact_box (M η : ℝ) : IsCompact (spaceTimeBox M η) := by
  refine (isCompact_Icc (a := fun _ : Fin 4 => -M) (b := fun _ => M)).of_isClosed_subset ?_ ?_
  · have h : IsClosed {z : Fin 4 → ℝ | ∀ a, |z a| ≤ M} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop)
    exact h.inter (isClosed_le continuous_const ((continuous_apply 2).sub (continuous_apply 0)))
  · exact fun z hz => ⟨fun a => (abs_le.1 (hz.1 a)).1, fun a => (abs_le.1 (hz.1 a)).2⟩

lemma field_tight {α : unitInterval} (hα : 0 < (α : ℝ)) (hm : MarkedClocks α P N B)
    (h : BoxControl P N B c) (hM : 1 ≤ M) (hη : 0 < η) (hη1 : η ≤ 1) :
    FieldTight P N B c M η := by
  intro n hn hlim
  let _ : MeasurableSpace C(spaceTimeBox M η, ℝ) := borel _
  have : BorelSpace C(spaceTimeBox M η, ℝ) := ⟨rfl⟩
  have : CompactSpace (spaceTimeBox M η) := isCompact_iff_compactSpace.1 (isCompact_box M η)
  have := second_countable (spaceTimeBox M η)
  let I : ℕ → Ω × Ω → C(spaceTimeBox M η, ℝ) := fun m ω =>
    ⟨fun z => rescaledField (wholeAxis N B ω) c (n m) z,
      (rescaledField_cont _ c (n m)).comp continuous_subtypeVal⟩
  have hI (m : ℕ) : AEMeasurable (I m) (P.prod P) := by
    refine ⟨fun ω => ⟨fun z => readField (wholeAxis N B ω) c (n m) z,
      (readField_cont _ c (n m)).comp continuous_subtypeVal⟩, ?_, ?_⟩
    · exact measurable_of_values fun z =>
        (readField_meas c (n m) z).comp (axis_meas hm)
    · filter_upwards [readField_ae hα hm c (n m)] with ω hω
      ext z
      exact (congrFun hω z).symm
  refine ⟨I, fun _ _ _ => rfl, hI, ?_⟩
  refine tight_of_eventually fun ε hε r hr => ?_
  obtain ⟨A, δ, hδ, hδ1, hev⟩ := good_event h (show 1 ≤ M + 1 by linarith)
    (half_pos hη) (by linarith) hε (show 0 < r / 3 by positivity)
  obtain ⟨F, hF, hcov⟩ := net_of_modulus (K := spaceTimeBox M η) (A := A) (half_pos hδ)
    (show 0 < r / 3 by positivity)
  rw [show 3 * (r / 3) = r by ring] at hcov
  refine ⟨F, hF, ?_⟩
  filter_upwards [hlim.eventually hev, hlim.eventually (large hη hδ)] with m hm' ⟨n1, n2, n3, n4⟩
  have hcl : IsClosed (⋃ f ∈ F, closedBall f r) :=
    hF.isClosed_biUnion fun f _ => isClosed_closedBall
  rw [Measure.map_apply_of_aemeasurable (hI m) hcl.measurableSet.compl]
  refine le_trans (measure_mono ?_) hm'
  intro ω hω hg
  refine hω (hcov ⟨fun z => ?_, fun z w hd => ?_⟩)
  · exact field_bounded n1 n2 hg.1 z.2
  · refine field_modulus n1 n2 hδ hδ1 n3 n4 hg.2 z.2 w.2 fun a => ?_
    exact (dist_le_pi_dist (z : Fin 4 → ℝ) w a).trans hd

/-! ### The steps and the target -/

/-- Step 3 for L:goe-compact. -/
theorem boxInterpolation : InterpolationSupply.{u} :=
  fun _ hα _ _ _ _ _ _ _ hm h _ _ hM hη hη1 =>
    ⟨field_tight hα hm h hM hη hη1, field_close h hM hη hη1⟩

/-- **Tightness on one compact set**, for T:goe-flat. -/
theorem compactTarget : CompactTarget.{u} :=
  fun α hα v hv S _ P _ N B hm => boxInterpolation α hα (v 0) S P N B hm
    (boxControl α hα v S P N B hm (slabInputs α hα v hv S P N B hm))

end TetrominoDeposition.Goe
