/-
Le Chen. Growth of two-sided Brownian motion, proof of Goe.LineGrowth: the maximal bound on
the intervals of length 2^j r on both sides of a site, and then Borel-Cantelli. Book, Chapter
18.
-/
module

public import TetrominoDeposition.Goe.Line.Maximal
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.Line

variable {S : Type} [MeasurableSpace S] {Q : Measure S} {V : ℝ≥0} {B : S → ℝ → ℝ}

/-- At rate zero the motion is zero. -/
theorem rate_zero [IsProbabilityMeasure Q] (hB : LineBrownian Q 0 B) :
    ∀ᵐ s ∂Q, ∀ x, B s x = 0 := by
  have key : ∀ a b : ℝ, a ≤ b → ∀ᵐ s ∂Q, B s b - B s a = 0 := by
    intro a b hab
    have hl := hB.gaussian a b hab
    rw [zero_mul, gaussianReal_zero_var] at hl
    exact hl.ae_eq_of_dirac
  have h1 (x : ℝ) : ∀ᵐ s ∂Q, B s x = 0 := by
    rcases le_total 0 x with hx | hx
    · filter_upwards [key 0 x hx] with s hs
      simpa [hB.pinned s] using hs
    · filter_upwards [key x 0 hx] with s hs
      simpa [hB.pinned s] using hs
  have h2 : ∀ᵐ s ∂Q, ∀ q : ℚ, B s q = 0 := ae_all_iff.2 fun q => h1 q
  filter_upwards [h2] with s hs
  exact congrFun (Continuous.ext_on Rat.denseRange_cast (hB.continuous s) continuous_const
    (by rintro _ ⟨q, rfl⟩; exact hs q))

/-- The constant of the growth bound. -/
def growthConst (V : ℝ≥0) : ℝ := 8 * (1 + V)

lemma const_pos (V : ℝ≥0) : 0 < growthConst V := by unfold growthConst; positivity

/-- The cost at the scale 2^j r. -/
lemma scale_cost (hV : 0 < V) {r u : ℝ} (hr : 0 < r) (hu : 1 ≤ u) (j : ℕ) :
    Real.exp (-((growthConst V * √u * √r * 2 ^ j / 2) ^ 2 / (2 * V * (2 ^ j * r)))) ≤
      Real.exp (-u) * (1 / 2) ^ j := by
  have v : (0 : ℝ) < V := hV
  have p : (0 : ℝ) < 2 ^ j := by positivity
  have e : (growthConst V * √u * √r * 2 ^ j / 2) ^ 2 / (2 * V * (2 ^ j * r)) =
      8 * (1 + (V : ℝ)) ^ 2 / V * (u * 2 ^ j) := by
    have a : √u ^ 2 = u := Real.sq_sqrt (by linarith)
    have b : √r ^ 2 = r := Real.sq_sqrt hr.le
    rw [div_pow, mul_pow, mul_pow, mul_pow, a, b, growthConst]
    field_simp
    ring
  have c : 1 ≤ 8 * (1 + (V : ℝ)) ^ 2 / V := by
    rw [le_div_iff₀ v]; nlinarith [sq_nonneg (V : ℝ)]
  have d : u + j ≤ u * 2 ^ j := by
    have : (j : ℝ) + 1 ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
    have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
    nlinarith
  have f : u + j ≤ 8 * (1 + (V : ℝ)) ^ 2 / V * (u * 2 ^ j) :=
    d.trans (le_mul_of_one_le_left (by positivity) c)
  have g : Real.exp (-(j : ℝ)) ≤ (1 / 2) ^ j := by
    have : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc Real.exp (-(j : ℝ)) = Real.exp (-1) ^ j := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le this j
  rw [e]
  calc _ ≤ Real.exp (-u + -j) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-u) * Real.exp (-(j : ℝ)) := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left g (Real.exp_pos _).le

/-- The scale of a distance. -/
lemma scale_of {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    ∃ j : ℕ, d ≤ 2 ^ j * r ∧ 2 ^ j * r ≤ 2 * (r + d) := by
  classical
  have ex : ∃ j : ℕ, d ≤ 2 ^ j * r := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (d / r) (one_lt_two (α := ℝ))
    exact ⟨j, ((div_lt_iff₀ hr).1 hj).le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases h : Nat.find ex with _ | k
  · simp only [pow_zero]; linarith
  · have := not_le.1 (Nat.find_min ex (by rw [h]; exact Nat.lt_succ_self k))
    rw [pow_succ]
    linarith

theorem growth_tail [IsProbabilityMeasure Q] (hB : LineBrownian Q V B) {r u : ℝ} (x : ℝ)
    (hr : 0 < r) (hu : 1 ≤ u) :
    Q {s | ∃ z : ℝ, growthConst V * √u * (√r + |z - x| / √r) < |B s z - B s x|} ≤
      ENNReal.ofReal (growthConst V * Real.exp (-u)) := by
  have C0 := const_pos V
  have r0 : 0 < √r := Real.sqrt_pos.2 hr
  rcases eq_zero_or_pos V with rfl | hV
  · refine le_of_eq_of_le ?_ zero_le
    rw [← nonpos_iff_eq_zero, ← ae_iff.1 (rate_zero hB)]
    refine measure_mono fun s ⟨z, hz⟩ hs => ?_
    rw [hs, hs, sub_zero, abs_zero] at hz
    exact hz.not_ge (by positivity)
  let b (j : ℕ) : ℝ := growthConst V * √u * √r * 2 ^ j / 2
  have b0 (j : ℕ) : 0 ≤ b j := by positivity
  let E (j : ℕ) : Set S := {s | ∃ z ∈ Icc x (x + 2 ^ j * r), b j < |B s z - B s x|} ∪
    {s | ∃ z ∈ Icc (x - 2 ^ j * r) x, b j < |B s z - B s x|}
  have cover : {s | ∃ z : ℝ, growthConst V * √u * (√r + |z - x| / √r) < |B s z - B s x|} ⊆
      ⋃ j, E j := by
    rintro s ⟨z, hz⟩
    obtain ⟨j, h1, h2⟩ := scale_of hr (abs_nonneg (z - x))
    have h3 : b j ≤ growthConst V * √u * (√r + |z - x| / √r) := by
      have : √r * 2 ^ j / 2 ≤ √r + |z - x| / √r := by
        rw [← sub_nonneg]
        have e : √r + |z - x| / √r - √r * 2 ^ j / 2 =
            (2 * (r + |z - x|) - 2 ^ j * r) / (2 * √r) := by
          have : √r ^ 2 = r := Real.sq_sqrt hr.le
          field_simp
          rw [this]
          ring
        rw [e]
        exact div_nonneg (sub_nonneg.2 h2) (by positivity)
      calc b j = growthConst V * √u * (√r * 2 ^ j / 2) := by simp only [b]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    refine mem_iUnion.2 ⟨j, ?_⟩
    rcases le_total x z with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)] at h1
      exact .inl ⟨z, ⟨h, by linarith⟩, h3.trans_lt hz⟩
    · rw [abs_of_nonpos (sub_nonpos.2 h)] at h1
      exact .inr ⟨z, ⟨by linarith, h⟩, h3.trans_lt hz⟩
  have cost (j : ℕ) : Q (E j) ≤ ENNReal.ofReal (4 * Real.exp (-u) * (1 / 2) ^ j) := by
    have p : 0 ≤ 2 ^ j * r := by positivity
    have a := from_left hB (x := x) (y := x + 2 ^ j * r) (by linarith) (b0 j)
    have a' := from_right hB (x := x - 2 ^ j * r) (y := x) (by linarith) (b0 j)
    rw [add_sub_cancel_left] at a
    rw [sub_sub_cancel] at a'
    refine (measure_union_le _ _).trans ((add_le_add a a').trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [scale_cost hV hr hu j]
  have sum : Summable fun j : ℕ => 4 * Real.exp (-u) * (1 / 2 : ℝ) ^ j :=
    summable_geometric_two.mul_left _
  calc _ ≤ Q (⋃ j, E j) := measure_mono cover
    _ ≤ ∑' j, Q (E j) := measure_iUnion_le _
    _ ≤ ∑' j, ENNReal.ofReal (4 * Real.exp (-u) * (1 / 2) ^ j) := tsum_le_tsum cost
    _ = ENNReal.ofReal (4 * Real.exp (-u) * 2) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) sum, tsum_mul_left,
          tsum_geometric_two]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : 8 ≤ growthConst V := by
          unfold growthConst; linarith [V.coe_nonneg]
        nlinarith [Real.exp_pos (-u)]

theorem growth_limit [IsProbabilityMeasure Q] (hB : LineBrownian Q V B) :
    ∀ᵐ s ∂Q, Tendsto (fun z => B s z / z) (Bornology.cobounded ℝ) (𝓝 0) := by
  have C0 := const_pos V
  set C := growthConst V
  let E (n : ℕ) : Set S := {s | ∃ z : ℝ, C * √((n : ℝ) + 1) *
    (√(((n : ℝ) + 1) ^ 4) + |z - 0| / √(((n : ℝ) + 1) ^ 4)) < |B s z - B s 0|}
  have cost (n : ℕ) : Q (E n) ≤ ENNReal.ofReal (C * Real.exp (-1) * Real.exp (-1) ^ n) := by
    refine (growth_tail hB 0 (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])).trans ?_
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    change C * _ = _
    rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    ring_nf
  have fin : ∑' n, Q (E n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum cost)
    exact ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by norm_num))).mul_left _).tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem fin] with s hs
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
  obtain ⟨n, hn, hnN⟩ := (hs.and (eventually_ge_atTop N)).exists
  have m0 : (0 : ℝ) < n + 1 := by positivity
  have hm : 2 * C / ε < n + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hnN
    linarith
  -- one scale controls the whole line
  have line (z : ℝ) : |B s z| ≤ C * (n + 1) ^ 3 + C / (n + 1) * |z| := by
    have h := not_lt.1 (not_exists.1 hn z)
    have sq : √(((n : ℝ) + 1) ^ 4) = (n + 1) ^ 2 := by
      rw [show ((n : ℝ) + 1) ^ 4 = ((n + 1) ^ 2) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [hB.pinned, sub_zero, sub_zero, sq] at h
    refine h.trans ?_
    have le : √((n : ℝ) + 1) ≤ n + 1 :=
      Real.sqrt_le_iff.2 ⟨m0.le, by nlinarith [n.cast_nonneg (α := ℝ)]⟩
    calc _ ≤ C * (n + 1) * (((n : ℝ) + 1) ^ 2 + |z| / (n + 1) ^ 2) := by gcongr
      _ = _ := by field_simp
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop
    (2 * (C * ((n : ℝ) + 1) ^ 3) / ε)] with z hz
  rw [Real.norm_eq_abs] at hz
  have z0 : 0 < |z| := lt_of_le_of_lt (by positivity) hz
  rw [Real.dist_eq, sub_zero, abs_div, div_lt_iff₀ z0]
  refine (line z).trans_lt ?_
  have h1 : 2 * (C * ((n : ℝ) + 1) ^ 3) < ε * |z| := by
    have := (div_lt_iff₀ hε).1 hz; linarith
  have h2 : C / (n + 1) * |z| ≤ ε / 2 * |z| := by
    refine mul_le_mul_of_nonneg_right ?_ z0.le
    rw [div_le_iff₀ m0]
    have := (div_lt_iff₀ hε).1 hm
    linarith
  linarith

/-- **Growth.** -/
theorem lineGrowth : LineGrowth := fun V => ⟨growthConst V, const_pos V,
  fun _ _ _ _ _ hB => ⟨fun _ x _ hr hu => growth_tail hB x hr hu, growth_limit hB⟩⟩

end TetrominoDeposition.Goe.Line
