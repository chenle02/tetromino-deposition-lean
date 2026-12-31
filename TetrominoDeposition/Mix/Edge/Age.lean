/-
Le Chen. The edge, module 10: a profile of uniform age, E:power-edge-age,
with the constant and the first age chosen before the fraction. The distance is read on the
sticky clock, |x - y| / (α r).
-/
module

public import TetrominoDeposition.Mix.Edge.Mean
public import TetrominoDeposition.Cell.Edge.Age

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

variable {α : unitInterval} {P : Measure Film} [IsProbabilityMeasure P]

/-- The excess (f_r(0) − r v0)₊ has mean at most 2 M_r. -/
lemma excess_le {ε K T : ℝ} (E : Triple α P ε K T) {r : Time} (hr1 : 1 ≤ (α:ℝ) * r)
    (hrT : (α:ℝ) * r ≤ T) :
    ∫ f, max (prof r 0 f - r * v0 P) 0 ∂P ≤ 2 * Mu α K r := by
  have hcP := E.clocks
  have hα := E.pos
  set M := Mu α K r
  have hM : 0 < M := E.scale_pos (by linarith)
  set W := fun f => max (prof r 0 f - r * (v0 P)) 0
  have hXm : ∫ f, |Xs P α r f| ^ pe ∂P ≤ M ^ pe := (E.sizes r hr1 hrT).1
  have hXi := E.Xs_pow r
  have hb : Integrable (fun f => |prof r 0 f - r * (v0 P)|) P :=
    ((prof_int hcP hα r 0).sub (integrable_const _)).abs
  have hWi : Integrable W P :=
    hb.mono'
      (((prof_meas r 0).sub_const _).max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun f => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hbd : Integrable (fun f => M + |Xs P α r f| ^ pe / M ^ 79) P :=
    (integrable_const M).add (hXi.div_const _)
  have hpt : ∀ᵐ f ∂P, W f ≤ M + |Xs P α r f| ^ pe / M ^ 79 := by
    filter_upwards [film_ready hcP] with f hf
    have hW0 : 0 ≤ W f := le_max_right _ _
    have hWX : W f ≤ Xs P α r f := by
      simp only [W]
      rw [prof_flat hf]
      exact max_le (le_Xs (zero_mem_sites _) f) (Xs_nonneg P α r f)
    have h1 := le_add_pow hW0 hM
    have h2 : |W f| ^ pe ≤ |Xs P α r f| ^ pe := by
      rw [abs_of_nonneg hW0, abs_of_nonneg (hW0.trans hWX)]
      exact pow_le_pow_left₀ hW0 hWX pe
    have h3 : |W f| ^ pe / M ^ 79 ≤ |Xs P α r f| ^ pe / M ^ 79 :=
      div_le_div_of_nonneg_right h2 (by positivity)
    linarith
  have h := integral_mono_ae hWi hbd hpt
  rw [integral_add (integrable_const M) (hXi.div_const _), integral_const, integral_div,
    probReal_univ, one_smul] at h
  have e : M ^ pe / M ^ 79 = M := by
    rw [show pe = 79 + 1 from rfl, pow_succ]; field_simp
  have h4 : (∫ f, |Xs P α r f| ^ pe ∂P) / M ^ 79 ≤ M ^ pe / M ^ 79 :=
    div_le_div_of_nonneg_right hXm (by positivity)
  linarith

/-- One age: if both joins hold with probability at least one half, then
E|f_s(x) − f_s(0)| ≤ 8 (m(s + r) − m(s) − m(r)) + (16 + 8 C) M_r. -/
theorem age_fixed {ε K T : ℝ} (E : Triple α P ε K T) (s : Time) {r : Time}
    (hr1 : 1 ≤ (α:ℝ) * r) (hrT : (α:ℝ) * r ≤ T) {C : ℝ} (hC : 0 ≤ C) {x : ℤ}
    (hJ : 1 / 2 ≤ P.real (twoJoin (v0 P) C (Mu α K r) r x)) :
    ∫ f, |prof s x f - prof s 0 f| ∂P ≤
      8 * (∫ f, prof (s + r) 0 f ∂P - ∫ f, prof s 0 f ∂P - ∫ f, prof r 0 f ∂P) +
        (16 + 8 * C) * Mu α K r := by
  have hM : 0 < Mu α K r := E.scale_pos (by linarith)
  have h1 := age_lower E.clocks E.pos s r hJ
  have h2 := age_upper E.clocks E.pos s r (v0 := v0 P) (mul_nonneg hC hM.le) x
  have h3 := excess_le E hr1 hrT
  linarith

/-- Two joins that each fail with mass at most a quarter hold together with mass a half. -/
lemma two_half {v C M : ℝ} {r : Time} {x : ℤ}
    (c1 : P (joinSet v C M r x)ᶜ ≤ ENNReal.ofReal (1 / 4))
    (c0 : P (joinSet v C M r 0)ᶜ ≤ ENNReal.ofReal (1 / 4)) :
    1 / 2 ≤ P.real (twoJoin v C M r x) := by
  have hc : P (twoJoin v C M r x)ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    rw [twoJoin, Set.compl_inter]
    refine (measure_union_le _ _).trans ?_
    calc _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add c1 c0
      _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hr := ENNReal.toReal_le_of_le_ofReal (by norm_num) hc
  rw [← measureReal_def, probReal_compl_eq_one_sub (twoJoin_meas v C M r x)] at hr
  linarith

/-- The near sites |d| ≤ α r / 120, averaged over the grid of ages. -/
theorem near_age : ∃ K₀ r₀ : ℝ, 0 < K₀ ∧ 1 ≤ r₀ ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε K T : ℝ),
      Triple α P ε K T → ∀ r : Time, r₀ ≤ (α:ℝ) * r → (α:ℝ) * r ≤ T → ∀ b : Time,
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℤ, |(d:ℝ)| ≤ α * r / 120 →
        ageAvg P b r n d ≤ K₀ * Mu α K r := by
  obtain ⟨Cp, r₁, hCp, hr₁, hpair⟩ := edge_pair (η := 1 / 4) (by norm_num)
  obtain ⟨r₂, hr₂, hmean⟩ := edge_mean (θ := 1) one_pos
  refine ⟨32 + 8 * Cp, max (max r₁ r₂) 1, by positivity, le_max_right _ _,
    fun α P _ ε K T E r hr hrT b => ?_⟩
  have hcP := E.clocks
  have hα := E.pos
  have hr1 : 1 ≤ (α:ℝ) * r := (le_max_right _ _).trans hr
  have hrr₁ : r₁ ≤ (α:ℝ) * r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hrr₂ : r₂ ≤ (α:ℝ) * r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrpos : 0 < r := by
    have : (0:ℝ) < r := pos_of_mul_pos_right (by linarith : 0 < (α:ℝ) * r) hα.le
    exact_mod_cast this
  have hev := Filter.Tendsto.eventually_le_const (u := (r:ℝ) * v0 P + 1)
    (lt_add_one ((r:ℝ) * v0 P))
    (drift_film hcP hα b hrpos)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨n₀, fun n hn d hd => ?_⟩
  have hdrift := hn₀ n hn
  set M := Mu α K r
  have hM : 0 < M := E.scale_pos (by linarith)
  have hM1 : 1 ≤ M := by
    have hp : 1 ≤ ((α:ℝ) * r) ^ Cell.Edge.ae :=
      Real.one_le_rpow hr1 (by norm_num [Cell.Edge.ae])
    have h1 : 1 ≤ K * ((α:ℝ) * r) ^ Cell.Edge.ae := one_le_mul_of_one_le_of_one_le E.one_le hp
    simp only [M, Mu]
    rw [le_div_iff₀ E.root_pos]
    linarith [Triple.root_le (α := α)]
  have hJ : 1 / 2 ≤ P.real (twoJoin (v0 P) Cp M r d) :=
    two_half (join_compl hcP (hpair α P ε K T E r hrr₁ hrT d hd))
      (join_compl hcP (hpair α P ε K T E r hrr₁ hrT 0
        (by simp only [Int.cast_zero, abs_zero]; positivity)))
  set a : ℕ → ℝ := fun k => ∫ f, prof (Cell.Edge.age b r k) 0 f ∂P
  set mr := ∫ f, prof r 0 f ∂P
  have hk : ∀ k ∈ range n, ∫ f, |prof (Cell.Edge.age b r k) d f - prof (Cell.Edge.age b r k) 0 f|
      ∂P ≤
      8 * (a (k + 1) - a k - mr) + (16 + 8 * Cp) * M := by
    intro k _
    have h := age_fixed E (Cell.Edge.age b r k) hr1 hrT hCp.le hJ
    rwa [age_succ] at h
  have hsum := sum_le_sum hk
  rw [tele_sum] at hsum
  have hmr : (r:ℝ) * (v0 P) - M ≤ mr := by
    have h := hmean α P ε K T E r hrr₂ hrT
    have e : ∫ f, prof r 0 f ∂P = ∫ f, flat frames flags r 0 f ∂P := prof_mean_flat hcP r
    rw [← e] at h
    linarith
  have ha0 : a 0 = ∫ f, prof b 0 f ∂P := by simp only [a, age_zero]
  rcases Nat.eq_zero_or_pos n with h0 | hnpos
  · simp only [ageAvg, h0, range_zero, sum_empty, Nat.cast_zero, div_zero]
    positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hnpos
  have hdr : (a n - a 0) / n ≤ (r:ℝ) * (v0 P) + 1 := by rw [ha0]; exact hdrift
  have hdr' : a n - a 0 ≤ n * ((r:ℝ) * (v0 P) + 1) := by
    rw [div_le_iff₀ hn'] at hdr; linarith
  unfold ageAvg
  rw [div_le_iff₀ hn']
  have hfin : 8 * (a n - a 0) + n * ((16 + 8 * Cp) * M - 8 * mr) ≤ (32 + 8 * Cp) * M * n := by
    have e1 : 8 * (a n - a 0) ≤ 8 * (n * ((r:ℝ) * (v0 P) + 1)) := by linarith
    have e2 : (n:ℝ) * ((16 + 8 * Cp) * M - 8 * mr) ≤
        n * ((16 + 8 * Cp) * M - 8 * ((r:ℝ) * (v0 P) - M)) :=
      mul_le_mul_of_nonneg_left (by linarith) hn'.le
    have e3 : 8 * (n * ((r:ℝ) * (v0 P) + 1)) + n * ((16 + 8 * Cp) * M - 8 * ((r:ℝ) * (v0 P) - M)) =
        n * (8 + (24 + 8 * Cp) * M) := by ring
    have e4 : (n:ℝ) * (8 + (24 + 8 * Cp) * M) ≤ (32 + 8 * Cp) * M * n := by nlinarith
    linarith
  linarith

/-- **E:power-edge-age, uniformly.** -/
theorem age_film : ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε K T : ℝ),
      Triple α P ε K T → ∀ r : Time, r₀ ≤ (α:ℝ) * r → (α:ℝ) * r ≤ T → ∀ b : Time,
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x y : ℤ,
        (∑ k ∈ range n, ∫ f, |prof (Cell.Edge.age b r k) x f -
            prof (Cell.Edge.age b r k) y f| ∂P) / n ≤
          C * Mu α K r * (1 + |(x:ℝ) - y| / (α * r)) := by
  obtain ⟨K₀, r₁, hK, hr₁, hnear⟩ := near_age
  refine ⟨240 * K₀, max r₁ 240, by positivity, hr₁.trans (le_max_left _ _),
    fun α P _ ε K T E r hr hrT b => ?_⟩
  have hcP := E.clocks
  have hα := E.pos
  have hrr₁ : r₁ ≤ (α:ℝ) * r := (le_max_left _ _).trans hr
  have hαr : 240 ≤ (α:ℝ) * r := (le_max_right _ _).trans hr
  obtain ⟨n₀, hn₀⟩ := hnear α P ε K T E r hrr₁ hrT b
  refine ⟨n₀, fun n hn x y => ?_⟩
  set M := Mu α K r
  have hM : 0 < M := E.scale_pos (by linarith)
  set w : ℕ := ⌊(α:ℝ) * r / 120⌋₊ with hwdef
  have hwlt : (α:ℝ) * r / 120 < w + 1 := Nat.lt_floor_add_one _
  have hw1 : (α:ℝ) * r / 240 ≤ w := by linarith
  have hwr : (w:ℝ) ≤ α * r / 120 := Nat.floor_le (by positivity)
  have hwpos : 0 < w := by
    have : (0:ℝ) < w := by linarith
    exact_mod_cast this
  have hnear' : ∀ d : ℤ, d.natAbs ≤ w → ageAvg P b r n d ≤ K₀ * M := by
    intro d hd
    refine hn₀ n hn d ?_
    have h : |(d:ℝ)| ≤ w := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hd
    exact h.trans hwr
  set d : ℤ := x - y with hddef
  have hlt := Nat.lt_div_mul_add (a := d.natAbs) hwpos
  set m : ℕ := d.natAbs / w
  have hdm : d.natAbs ≤ (m + 1) * w := by
    rw [add_mul, one_mul]; omega
  have hA := subdiv (ageAvg_sub_add hcP hα b r n) (mul_nonneg hK.le hM.le) hnear' m d hdm
  have hL : (∑ k ∈ range n, ∫ f, |prof (Cell.Edge.age b r k) x f - prof (Cell.Edge.age b r k) y f|
      ∂P) / n =
      ageAvg P b r n d := by
    unfold ageAvg
    congr 1
    exact sum_congr rfl fun k _ => prof_diff hcP _ x y
  rw [hL]
  refine hA.trans ?_
  have hdabs : |(x:ℝ) - y| = |(d:ℝ)| := by rw [hddef]; push_cast; rfl
  have hm : (m:ℝ) ≤ |(d:ℝ)| / w := by
    have h := Nat.cast_div_le (α := ℝ) (m := d.natAbs) (n := w)
    rwa [Nat.cast_natAbs, Int.cast_abs] at h
  have hdw : |(d:ℝ)| / w ≤ 240 * (|(d:ℝ)| / (α * r)) := by
    have hpos : (0:ℝ) < α * r / 240 := by positivity
    calc |(d:ℝ)| / w ≤ |(d:ℝ)| / (α * r / 240) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hpos hw1
      _ = 240 * (|(d:ℝ)| / (α * r)) := by field_simp
  have hm1 : (m:ℝ) + 1 ≤ 240 * (1 + |(x:ℝ) - y| / (α * r)) := by
    rw [hdabs, mul_add, mul_one]; linarith
  calc ((m:ℝ) + 1) * (K₀ * M) ≤ 240 * (1 + |(x:ℝ) - y| / (α * r)) * (K₀ * M) :=
        mul_le_mul_of_nonneg_right hm1 (by positivity)
    _ = 240 * K₀ * M * (1 + |(x:ℝ) - y| / (α * r)) := by ring

end TetrominoDeposition.Mix.Edge
