/-
Le Chen. The flat value of the geometric model converges to the flat value of its limit, given
the two quadratic strips: the one of the lattice and the one of the limit. We read the flat
time at the label n/3 at the level n = 3 · 2^q, whose site is zero. The law is the same at
every label. The strip keeps the best start in a bounded window. There the passages are near a
continuous function, and one path at a time gives the limit of the maximum.
-/
module

public import TetrominoDeposition.Goe.GeoLimitTarget
public import TetrominoDeposition.Goe.GeoEstimateTarget
import TetrominoDeposition.Goe.GeoPassageProof
import TetrominoDeposition.Goe.StationaryBTransfer
import TetrominoDeposition.Goe.StationaryBStarts
import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped Topology ENNReal

namespace TetrominoDeposition.Goe
namespace Geo

open StationaryB

/-! ### Units -/

private lemma sigma_pos : 0 < sigma := by unfold sigma; positivity

private lemma ell_pos : 0 < ell := by have := sigma_pos; unfold ell; positivity

private lemma scale_pos (q : ℕ) : (0 : ℝ) < scale q := by
  have : 0 < scale q := by unfold scale; positivity
  exact_mod_cast this

private lemma scale_cast (q : ℕ) : (scale q : ℝ) = 3 * ((2 ^ q : ℤ) : ℝ) := by
  unfold scale; push_cast; ring

private lemma scale_atTop : Tendsto (fun q => (scale q : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun q => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  have h : q ≤ scale q := by unfold scale; have := q.lt_two_pow_self; omega
  exact_mod_cast h

private lemma levels_one (q : ℕ) : levels 1 q = scale q := by
  rw [levels, one_mul, Nat.floor_natCast]

/-- The label n/3 at the level n has the site zero. -/
private lemma site_end (q : ℕ) : site (scale q) (levels 1 q) (2 ^ q) = 0 := by
  rw [site, levels_one, Int.cast_natCast, scale_cast, mul_div_cancel_left₀ _ (by norm_num),
    sub_self, zero_div]

/-! ### The flat time at the label n/3 -/

/-- The scaled flat time at the label n/3. -/
private noncomputable def read (q : ℕ) (w : Weights) : ℝ :=
  (flatTime w (scale q) (2 ^ q) - 3 * scale q) / (sigma * (scale q : ℝ) ^ (1 / 3 : ℝ))

private lemma unit_pos (q : ℕ) : 0 < sigma * (scale q : ℝ) ^ (1 / 3 : ℝ) :=
  mul_pos sigma_pos (Real.rpow_pos_of_pos (scale_pos q) _)

private lemma le_read {q : ℕ} {w : Weights} {i : ℤ} (h : Reach i (scale q) (2 ^ q)) :
    scaled (scale q) w (scale q) i (2 ^ q) ≤ read q w :=
  div_le_div_of_nonneg_right ((flatMaximum w (scale q) (2 ^ q)).2
    ⟨i, ⟨by linarith [h.2], h.1⟩, rfl⟩) (unit_pos q).le

/-- The maximum is attained at a start whose site is at most R. -/
private def Local (R : ℝ) (q : ℕ) (w : Weights) : Prop :=
  ∃ i, |site (scale q) 0 i| ≤ R ∧ scaled (scale q) w (scale q) i (2 ^ q) = read q w

private lemma local_of_strip {c C u R : ℝ} (hc : 0 < c) (hC : 0 < C) (hu : 1 ≤ u)
    (hR : 2 * C * u / (c * ell ^ 2) + 1 ≤ R) {q : ℕ} {w : Weights}
    (h : ∀ i, Reach i (scale q) (2 ^ q) → InStrip c C u w i 0 (scale q) (2 ^ q)) :
    Local R q w := by
  obtain ⟨⟨i, ⟨h1, h2⟩, h3⟩, h4⟩ := flatMaximum w (scale q) (2 ^ q)
  have hl := ell_pos
  have hn := scale_pos q
  have e := scale_cast q
  have r0 : Reach 0 (scale q) (2 ^ q) := by
    refine ⟨by positivity, ?_⟩
    have : (((2 : ℤ) ^ q : ℤ) : ℝ) ≤ ((0 + scale q : ℤ) : ℝ) := by push_cast at e ⊢; linarith
    exact_mod_cast this
  have ri : Reach i (scale q) (2 ^ q) := ⟨h2, by linarith⟩
  have o0 : offset 0 (scale q) (2 ^ q) = 0 := by
    rw [offset, e]; push_cast; ring_nf
  have a0 := (h 0 r0).1
  have ai := (h i ri).2
  have hle : centred w 0 0 (scale q) (2 ^ q) ≤ centred w i 0 (scale q) (2 ^ q) :=
    (h4 ⟨0, ⟨by linarith [r0.2], r0.1⟩, rfl⟩).trans h3.ge
  rw [o0] at a0
  have p3 : 0 < (scale q : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn _
  have p2 : 0 < (scale q : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn _
  have key : c * offset i (scale q) (2 ^ q) ^ 2 ≤ 2 * C * u := by
    have := le_of_mul_le_mul_right (a0.trans (hle.trans ai)) p3
    linarith
  have hs : site (scale q) 0 i * ell = -offset i (scale q) (2 ^ q) := by
    rw [site, offset, e]
    push_cast
    field_simp
    ring
  refine ⟨i, ?_, by rw [scaled, read]; exact congrArg (· / _) h3⟩
  have hR1 : 1 ≤ R := le_trans (le_add_of_nonneg_left (by positivity)) hR
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  have h5 : site (scale q) 0 i ^ 2 ≤ 2 * C * u / (c * ell ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc site (scale q) 0 i ^ 2 * (c * ell ^ 2) = c * (site (scale q) 0 i * ell) ^ 2 := by ring
      _ ≤ 2 * C * u := by rw [hs, neg_sq]; exact key
  nlinarith

/-! ### One path -/

private lemma root_square {n : ℝ} (hn : 0 < n) :
    n ^ (2 / 3 : ℝ) = (n ^ (1 / 3 : ℝ)) ^ 2 ∧ n = (n ^ (1 / 3 : ℝ)) ^ 3 := by
  constructor
  · rw [← Real.rpow_mul_natCast hn.le]; norm_num
  · rw [← Real.rpow_mul_natCast hn.le]; norm_num

/-- The start with a site next to x is reachable at large scales. -/
private lemma reach_near (x : ℝ) : ∀ᶠ q : ℕ in atTop,
    Reach ⌊x * (ell * (scale q : ℝ) ^ (2 / 3 : ℝ))⌋ (scale q) (2 ^ q) := by
  have hr : Tendsto (fun q => (scale q : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp scale_atTop
  have hl := ell_pos
  filter_upwards [hr.eventually_ge_atTop (3 * (|x| * ell + 1)), hr.eventually_ge_atTop 1]
    with q h1 h2
  obtain ⟨e1, e2⟩ := root_square (scale_pos q)
  have e3 := scale_cast q
  set r := (scale q : ℝ) ^ (1 / 3 : ℝ) with hrdef
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ h2
  have h3 : (|x| * ell + 1) * r ^ 2 ≤ r ^ 3 / 3 := by nlinarith
  have h4 : |x * (ell * (scale q : ℝ) ^ (2 / 3 : ℝ))| + 1 ≤ ((2 ^ q : ℤ) : ℝ) := by
    rw [e1, abs_mul, abs_of_pos (by positivity : 0 < ell * r ^ 2)]
    nlinarith
  have h5 := abs_le.1 (le_sub_iff_add_le.2 h4)
  constructor
  · rw [← Int.cast_le (R := ℝ)]
    exact (Int.floor_le _).trans (by linarith [h5.2])
  · rw [← Int.cast_le (R := ℝ)]
    have := Int.lt_floor_add_one (x * (ell * (scale q : ℝ) ^ (2 / 3 : ℝ)))
    push_cast at e3 h5 ⊢
    linarith [h5.1]

private lemma site_near (x : ℝ) : Tendsto (fun q : ℕ =>
    site (scale q) 0 ⌊x * (ell * (scale q : ℝ) ^ (2 / 3 : ℝ))⌋) atTop (𝓝 x) := by
  have hs : Tendsto (fun q => ell * (scale q : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp scale_atTop).const_mul_atTop ell_pos
  have h := (tendsto_const_nhds (x := x)).sub (hs.const_div_atTop 1)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [hs.eventually_gt_atTop 0] with q hq <;>
    rw [site, Int.cast_zero, zero_div, sub_zero]
  · rw [le_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne']
    linarith [Int.lt_floor_add_one (x * (ell * (scale q : ℝ) ^ (2 / 3 : ℝ)))]
  · rw [div_le_iff₀ hq]
    exact Int.floor_le _

private lemma path_limit {R : ℝ} {k : ℝ → ℝ → ℝ} (hk : Continuous (uncurry k))
    {L : C(Icc (-R) R × Icc (-R) R, ℝ)} (hL : ∀ x y, L (x, y) = k x y) {x₀ : ℝ} (h0 : |x₀| < R)
    (hmax : ∀ x, k x 0 ≤ k x₀ 0) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {w : ℕ → Weights}
    {I : ℕ → C(Icc (-R) R × Icc (-R) R, ℝ)} (hI : Tendsto I atTop (𝓝 L))
    (hloc : ∀ m, Local R (q m) (w m)) (hs : ∀ m, SliceNear 1 R (tol m) (q m) (w m) (I m)) :
    Tendsto (fun m => read (q m) (w m)) atTop (𝓝 (k x₀ 0)) := by
  have hR : 0 < R := (abs_nonneg _).trans_lt h0
  have near (m : ℕ) (i : ℤ) (hi : |site (scale (q m)) 0 i| ≤ R) :
      |scaled (scale (q m)) (w m) (scale (q m)) i (2 ^ q m) - k (site (scale (q m)) 0 i) 0| ≤
        tol m + dist (I m) L := by
    have h1 := hs m i (2 ^ q m) (abs_le.1 hi) (by rw [site_end]; exact ⟨by linarith, hR.le⟩)
    have h2 := ContinuousMap.dist_apply_le_dist (f := I m) (g := L)
      (⟨_, abs_le.1 hi⟩, ⟨site (scale (q m)) (levels 1 (q m)) (2 ^ q m),
        by rw [site_end]; exact ⟨by linarith, hR.le⟩⟩)
    rw [Real.dist_eq, hL] at h2
    simp only [site_end] at h1 h2
    have e : scaled (scale (q m)) (w m) (scale (q m)) i (2 ^ q m) =
        scaled (scale (q m)) (w m) (levels 1 (q m)) i (2 ^ q m) := by rw [levels_one]
    rw [e]
    exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  have small : Tendsto (fun m => tol m + dist (I m) L) atTop (𝓝 0) := by
    simpa using tol_zero.add (tendsto_iff_dist_tendsto_zero.1 hI)
  -- a reachable start with a site next to the best one
  let i : ℕ → ℤ := fun m => ⌊x₀ * (ell * (scale (q m) : ℝ) ^ (2 / 3 : ℝ))⌋
  have hi : Tendsto (fun m => site (scale (q m)) 0 (i m)) atTop (𝓝 x₀) := (site_near x₀).comp hq
  have low : Tendsto (fun m => k (site (scale (q m)) 0 (i m)) 0 - (tol m + dist (I m) L)) atTop
      (𝓝 (k x₀ 0)) := by
    have := ((hk.comp (Continuous.prodMk_left (0 : ℝ))).tendsto x₀).comp hi
    simpa using this.sub small
  have high : Tendsto (fun m => k x₀ 0 + (tol m + dist (I m) L)) atTop (𝓝 (k x₀ 0)) := by
    simpa using small.const_add (k x₀ 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ (.of_forall fun m => ?_)
  · filter_upwards [hq.eventually (reach_near x₀), hi.abs.eventually (gt_mem_nhds h0)] with m h1 h2
    have := (abs_le.1 (near m (i m) h2.le)).1
    linarith [le_read (w := w m) h1]
  · obtain ⟨a, h1, h2⟩ := hloc m
    have := (abs_le.1 (near m a h1)).2
    rw [h2] at this
    linarith [hmax (site (scale (q m)) 0 a)]

/-! ### The laws -/

private lemma flatTime_measurable (k : ℕ) : ∀ j : ℤ, Measurable fun w : Weights => flatTime w k j := by
  induction k with
  | zero => intro j; exact measurable_const
  | succ k ih =>
    intro j
    exact (((ih j).add_const 1).max (ih (j - 1))).add (measurable_pi_apply _)

private lemma flatTime_shift (w : Weights) (a : ℤ) (k : ℕ) : ∀ j : ℤ,
    flatTime (fun u => w (u.1 + a, u.2)) k j = flatTime w k (j + a) := by
  induction k with
  | zero => intro j; rfl
  | succ k ih => intro j; simp only [flatTime, ih, sub_add_eq_add_sub]

private lemma flatScaled_measurable (n : ℕ) : Measurable (flatScaled n) :=
  (((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (flatTime_measurable n 0)).sub_const
    _).div_const _

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {w : T → Weights} {φ : ℕ → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ → Ω → ℝ → ℝ → ℝ}

/-- The flat time has one law at the label n/3 and at the label zero. -/
private lemma read_law (hw : FairWeights μ w) (q : ℕ) :
    IdentDistrib (fun τ => read q (w τ)) (fun τ => flatScaled (scale q) (w τ)) μ μ := by
  have m1 : AEMeasurable (fun τ (u : ℤ × ℤ) => w τ (u.1 + 2 ^ q, u.2)) μ :=
    aemeasurable_pi_iff.2 fun u => (hw.law (u.1 + 2 ^ q, u.2)).aemeasurable
  have m2 : AEMeasurable (fun τ u => w τ u) μ := aemeasurable_pi_iff.2 fun u => (hw.law u).aemeasurable
  have ind : iIndepFun (fun (u : ℤ × ℤ) τ => w τ (u.1 + 2 ^ q, u.2)) μ :=
    hw.independent.precomp (g := fun u : ℤ × ℤ => (u.1 + 2 ^ q, u.2)) fun a b e => by
      simp only [Prod.mk.injEq, add_left_inj] at e
      exact Prod.ext e.1 e.2
  have h : IdentDistrib (fun τ (u : ℤ × ℤ) => w τ (u.1 + 2 ^ q, u.2)) (fun τ u => w τ u) μ μ := by
    refine ⟨m1, m2, ?_⟩
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map₀ m1).1 ind,
      (iIndepFun_iff_map_fun_eq_infinitePi_map₀ m2).1 hw.independent]
    congr 1
    funext u
    exact (hw.law _).map_eq.trans (hw.law u).map_eq.symm
  have e : (fun τ => read q (w τ)) =
      flatScaled (scale q) ∘ fun τ u => w τ (u.1 + 2 ^ q, u.2) := by
    funext τ
    simp only [read, flatScaled, comp_apply, flatTime_shift, zero_add]
  rw [e]
  exact h.comp (flatScaled_measurable _)

/-- The best start is in a bounded window, up to a small probability. -/
private lemma localized (strip : LatticeStrip) (hw : FairWeights μ w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R₀, ∀ R, R₀ ≤ R → ∀ q, Often μ δ fun τ => Local R q (w τ) := by
  obtain ⟨c, C, hc, hC, h⟩ := strip
  have h1 : Tendsto (fun u : ℝ => C * Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  obtain ⟨u, hu, hu1⟩ := ((h1.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop 1)).exists
  refine ⟨2 * C * u / (c * ell ^ 2) + 1, fun R hR q => ?_⟩
  have hn : 1 ≤ scale q := by unfold scale; have := Nat.one_le_two_pow (n := q); omega
  have b := (h T μ w hw 0 (2 ^ q) (scale q) u hn hu1).1
  have h2 : μ {τ | ¬ Local R q (w τ)} ≤ ENNReal.ofReal (C * Real.exp (-u)) := by
    refine (measure_mono ?_).trans b
    intro τ hτ hs
    refine hτ ?_
    exact local_of_strip hc hC hu1 hR fun i hi => hs i _ hi
      ⟨le_rfl, le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h2).trans hu.le

/-- In the limit the maximum over the starts is attained. -/
private lemma attained (hk : GeoLimit μ w φ P k) (hs : QuadraticStrip P k) :
    ∀ᵐ ω ∂P, ∃ x₀, ∀ x, k 1 ω x 0 ≤ k 1 ω x₀ 0 := by
  obtain ⟨c, C, n, hc, _, h⟩ := hs
  have ae : ∀ᵐ ω ∂P, ∃ u : ℝ, ∀ x : ℝ, -(C * x ^ 2) - C * u ^ n ≤ k 1 ω x 0 ∧
      k 1 ω x 0 ≤ -(c * x ^ 2) + C * u ^ n := by
    rw [ae_iff]
    have he : Tendsto (fun u : ℝ => ENNReal.ofReal (C * Real.exp (-u))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto he ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    refine le_trans (measure_mono ?_) (h 1 0 u one_pos hu)
    intro ω hω h'
    refine hω ⟨u, fun x => ?_⟩
    simpa using h' 0 (by simp) x
  filter_upwards [ae] with ω ⟨u, hu⟩
  have hcont : Continuous fun x => k 1 ω x 0 :=
    (hk.continuous 1 one_pos ω).comp (Continuous.prodMk_left (0 : ℝ))
  let R := max 1 (2 * (C * u ^ n) / c)
  have hz : (0 : ℝ) ∈ Icc (-R) R := abs_le.mp (by simp [R])
  obtain ⟨x₀, _, best⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hz⟩ hcont.continuousOn
  refine ⟨x₀, fun y => ?_⟩
  by_cases hy : |y| ≤ R
  · exact best (abs_le.mp hy)
  refine le_trans ?_ (best hz)
  have h1 : 1 ≤ |y| := (le_max_left _ _).trans (le_of_not_ge hy)
  have h2 : 2 * (C * u ^ n) ≤ |y| * c :=
    (div_le_iff₀ hc).mp ((le_max_right _ _).trans (le_of_not_ge hy))
  have h3 : |y| * c ≤ y ^ 2 * c := by
    rw [← sq_abs y, sq]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg y) h1) hc.le
  have low := (hu 0).1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
    zero_sub] at low
  change k 1 ω y 0 ≤ k 1 ω 0 0
  linarith [(hu y).2]

private lemma value_eq {f : ℝ → ℝ → ℝ} {x₀ : ℝ} (h : ∀ x, f x 0 ≤ f x₀ 0) :
    forward f (fun _ => 0) 0 = f x₀ 0 := by
  have hg : IsGreatest (range fun x => f x 0) (f x₀ 0) :=
    ⟨⟨x₀, rfl⟩, by rintro _ ⟨x, rfl⟩; exact h x⟩
  simp only [forward, zero_add, iSup, hg.csSup_eq]

private lemma value_measurable (hk : GeoLimit μ w φ P k) :
    Measurable fun ω => forward (k 1 ω) (fun _ => 0) 0 := by
  let d := range fun q : ℚ => (q : ℝ)
  have hd : Dense d := Rat.denseRange_cast
  let : Countable d := (countable_range _).to_subtype
  have e (ω : Ω) : (⨆ x : d, k 1 ω x 0) = forward (k 1 ω) (fun _ => 0) 0 := by
    have hc : Continuous fun x => k 1 ω x 0 :=
      (hk.continuous 1 one_pos ω).comp (Continuous.prodMk_left (0 : ℝ))
    simpa only [forward, zero_add] using hd.ciSup' hc
  simp_rw [← e]
  have m := hk.measurable 1 one_pos
  exact Measurable.iSup fun x => (measurable_pi_apply (0 : ℝ)).comp
    ((measurable_pi_apply (x : ℝ)).comp m)

/-- **The flat value of the limit**, from the two strips. -/
public theorem limitFlat_of_strips (strip : LatticeStrip) (limit : LimitStrip) : LimitFlat := by
  intro T Ω _ _ μ _ w φ P _ k hw hk
  have key : TendstoInDistribution (fun m τ => read (φ m) (w τ)) atTop
      (fun ω => forward (k 1 ω) (fun _ => 0) 0) (fun _ => μ) P := by
    refine weak (fun m => (read_law hw (φ m)).aemeasurable_fst)
      (value_measurable hk).aemeasurable fun δ hδ C hC => ?_
    obtain ⟨R₀, hR⟩ := localized strip hw (half_pos hδ)
    let r : ℕ → ℝ := fun j => max 1 (max R₀ j)
    have hr : Tendsto r atTop atTop := tendsto_atTop_mono
      (fun _ => le_max_of_le_right (le_max_right _ _)) tendsto_natCast_atTop_atTop
    refine exhaust (fun j ω => ∃ x₀, |x₀| < r j ∧ ∀ x, k 1 ω x 0 ≤ k 1 ω x₀ 0) ?_ fun j => ?_
    · filter_upwards [attained hk (limit T Ω μ w φ P k hw hk).1] with ω ⟨x₀, hx⟩
      filter_upwards [hr.eventually_gt_atTop |x₀|] with j hj
      exact ⟨x₀, hj, hx⟩
    · obtain ⟨I, J, hJ, conv, near⟩ :=
        hk.slices 1 ⟨1, 0, by norm_num⟩ one_pos le_rfl (r j) (le_max_left _ _)
      refine closed_upper conv (fun m τ => read (φ m) (w τ))
        (fun ω => forward (k 1 ω) (fun _ => 0) 0)
        (fun l m τ => Local (r j) (φ m) (w τ) ∧ SliceNear 1 (r j) (tol l) (φ m) (w τ) (I m τ))
        ?_ (δ := δ) ?_ (fun ω => ∃ x₀, |x₀| < r j ∧ ∀ x, k 1 ω x 0 ≤ k 1 ω x₀ 0) ?_ hC
      · intro l l' hl m τ h
        exact ⟨h.1, fun a b ha hb => (h.2 a b ha hb).trans (tol_anti hl)⟩
      · intro l
        have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (near _ (tol_pos l))
        rw [ENNReal.toReal_zero] at ht
        filter_upwards [ht.eventually_le_const (half_pos hδ)] with m hm
        have h : Often μ (δ / 2) fun τ => SliceNear 1 (r j) (tol l) (φ m) (w τ) (I m τ) := hm
        exact ((hR (r j) (le_max_of_le_right (le_max_left _ _)) (φ m)).and h).enlarge
          (by linarith)
      · refine .of_forall fun ω ⟨x₀, h0, hx⟩ m τ hm hG hI => ?_
        rw [value_eq hx]
        exact path_limit (hk.continuous 1 one_pos ω) (hJ ω) h0 hx
          (hk.mono.tendsto_atTop.comp hm) hI (fun l => (hG l).1) fun l => (hG l).2
  refine ⟨fun m => (read_law hw (φ m)).aemeasurable_snd, key.aemeasurable_limit, ?_⟩
  exact key.tendsto.congr fun m => Subtype.ext (read_law hw (φ m)).map_eq

end Geo
end TetrominoDeposition.Goe
