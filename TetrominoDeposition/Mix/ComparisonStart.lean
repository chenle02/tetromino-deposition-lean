/-
Le Chen. The common start of L:mix-comparison, `UniformCommonStart`, from
the directions, the gap and L:mix-a7. The search runs over 1, 2, 4, …, 2ⁿ parts with 2ⁿ of
order √s. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ComparisonFacts
public import TetrominoDeposition.Mix.ComparisonCoins
public import TetrominoDeposition.Cell.TwoProfiles.Search.Supply
public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Mix.FastPathRate.Boost
public import TetrominoDeposition.Speed.GradientSubadd

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter

namespace TetrominoDeposition.Mix.Comparison

open Graphical Cell Endgame Cell.TwoProfiles
open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-! ### The loss read by path tests -/

/-- From z a path to y whose weight is within l of that of every path to y, l in sticky units. -/
def Reaches (t : Time) (z y : ℤ) (l : ℝ) (r : Catalogue) : Prop :=
  ∃ q : ℤ, probe (Cell.TwoProfiles.window t) z y q r ∧
    ∀ x' q' : ℤ, probe (Cell.TwoProfiles.window t) x' y q' r → X.d * ((q' : ℝ) - q) ≤ l

variable {X}

lemma Reaches.mono {t : Time} {z y : ℤ} {l l' : ℝ} {r : Catalogue} (h : Reaches X t z y l r)
    (hl : l ≤ l') : Reaches X t z y l' r := by
  obtain ⟨q, h1, h2⟩ := h
  exact ⟨q, h1, fun x' q' h' => (h2 x' q' h').trans hl⟩

variable (X) in
lemma reaches_meas (t : Time) (z y : ℤ) {L : S → ℝ} (hL : Measurable L) :
    MeasurableSet {ω | Reaches X t z y (L ω) (catOf X.N X.B ω)} := by
  have hc := cat_meas X.clocks
  have hp (x q : ℤ) : MeasurableSet {ω | probe (Cell.TwoProfiles.window t) x y q (catOf X.N X.B ω)} :=
    hc (probe_meas _ _ _ _)
  have e : {ω | Reaches X t z y (L ω) (catOf X.N X.B ω)} = ⋃ q : ℤ,
      ({ω | probe (Cell.TwoProfiles.window t) z y q (catOf X.N X.B ω)} ∩ ⋂ x' : ℤ, ⋂ q' : ℤ,
        ({ω | probe (Cell.TwoProfiles.window t) x' y q' (catOf X.N X.B ω)}ᶜ ∪
          {ω | X.d * ((q' : ℝ) - q) ≤ L ω})) := by
    ext ω
    simp only [Reaches, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union,
      mem_compl_iff, imp_iff_not_or]
  rw [e]
  exact MeasurableSet.iUnion fun q => (hp z q).inter (MeasurableSet.iInter fun x' =>
    MeasurableSet.iInter fun q' => (hp x' q').compl.union (measurableSet_le measurable_const hL))

/-- The loss of the search gives the test. -/
lemma reaches_of {t : Time} {z y : ℤ} {l : ℝ} {ω : S} (hn : good (X.N ω))
    (h : passage (X.N ω) (marks (X.B ω)) 0 t z y ≠ ⊥)
    (hl : height (X.N ω) (X.B ω) t y 0 - fromStart (X.N ω) (marks (X.B ω)) t z y ≤ l) :
    Reaches X t z y (X.d * l) (catOf X.N X.B ω) := by
  obtain ⟨k, hk, hw⟩ := optimal_weight hn (zero_le (a := t)) h
  refine ⟨k, (probe_iff (w := Cell.TwoProfiles.window t) hn).2 ⟨k, hw, le_rfl⟩, fun x' q' h' => ?_⟩
  obtain ⟨a, ha, hq⟩ := (probe_iff (w := Cell.TwoProfiles.window t) hn).1 h'
  have h1 : (q' : ℝ) ≤ a := by exact_mod_cast hq
  have h2 := weight_le_flat hn ha
  have h3 : fromStart (X.N ω) (marks (X.B ω)) t z y = k := by
    rw [fromStart, hk]
    rfl
  have h4 : flow realStep (X.N ω) (marks (X.B ω)) 0 0 t y = height (X.N ω) (X.B ω) t y 0 := rfl
  refine mul_le_mul_of_nonneg_left ?_ X.d_pos.le
  rw [h3] at hl
  linarith

variable (X) in
lemma flat_real {s : ℝ} (hs : 0 ≤ s) (y : ℤ) {ω : S} (hn : good (X.N ω)) :
    X.score 0 s 0 y ω = X.d * height (X.N ω) (X.B ω) (X.physical s) y 0 - X.drift * s := by
  have h := FastPathRate.flat_height X hn s.toNNReal y
  have h0 : initialLine 0 = (0 : Profile ℝ) := by
    funext i
    simp [initialLine]
  rw [FastPathRate.clock_physical X, Real.coe_toNNReal s hs, h0] at h
  exact h

/-- The test gives a score with that loss. -/
lemma score_of {s : ℝ} (hs : 0 ≤ s) {z y : ℤ} {l : ℝ} {ω : S} (hn : good (X.N ω))
    (h : Reaches X (X.physical s) z y l (catOf X.N X.B ω)) :
    ∃ p, X.HasScore 0 s 0 z y ω p ∧ X.score 0 s 0 y ω - p ≤ l := by
  obtain ⟨q, h1, h2⟩ := h
  obtain ⟨a, ha, hqa⟩ := (probe_iff (w := Cell.TwoProfiles.window (X.physical s)) hn).1 h1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, passage (X.N ω) (marks (X.B ω)) 0 (X.physical s) z y = k :=
    ⟨_, (passage_coe hn (zero_le (a := X.physical s))).2
      (Set.Nonempty.isGreatest_csSup ⟨a, ha⟩ (weights_finite hn (zero_le (a := X.physical s))))⟩
  have hak : a ≤ k := ((passage_coe hn (zero_le (a := X.physical s))).1 hk).2 ha
  obtain ⟨⟨c, x', q'⟩, hr, hv⟩ := (profile_max (b := marks (X.B ω)) (s := 0) (t := X.physical s)
    (y := y) hn 0).1
  have hr' : q' ∈ weightsAt (X.N ω) (marks (X.B ω)) 0 (X.physical s) x' y := ⟨c, hr⟩
  have h3 := h2 x' q' ((probe_iff (w := Cell.TwoProfiles.window (X.physical s)) hn).2 ⟨q', hr', le_rfl⟩)
  have hv' : flow realStep (X.N ω) (marks (X.B ω)) 0 0 (X.physical s) y = q' := by
    rw [← hv]
    simp [Cell.offer]
  have hf : X.score 0 s 0 y ω = X.d * q' - X.drift * s := by
    rw [flat_real X hs y hn, ← hv']
    rfl
  refine ⟨X.d * k - X.drift * s + 0 * ((z : ℝ) - y), ⟨k, by rw [slab_zero]; exact hk, rfl⟩, ?_⟩
  have h5 : (q : ℝ) ≤ k := by exact_mod_cast hqa.trans hak
  have h6 := mul_le_mul_of_nonneg_left h5 X.d_pos.le
  rw [hf]
  linarith

/-! ### The flat height -/

variable (X) in
lemma flat_dev {s : ℝ} (hs : 0 ≤ s) (y : ℤ) {ω : S} (hn : good (X.N ω)) :
    height (X.N ω) (X.B ω) (X.physical s) y 0 - (X.physical s : ℝ) * rate X =
      (X.score 0 s 0 y ω - s * X.speed 0) / X.d := by
  rw [eq_div_iff X.d_pos.ne', flat_real X hs y hn]
  linear_combination -(physical_rate X hs)

/-- The mean distance of the flat height from the line, at every site. -/
lemma flat_mean_all {s M : ℝ} (hs : 0 ≤ s) (hM : 0 < M)
    (hi : Integrable (fun ω => (X.score 0 s 0 0 ω - s * X.speed 0) ^ 2) X.law)
    (h : ∫ ω, (X.score 0 s 0 0 ω - s * X.speed 0) ^ 2 ∂X.law ≤ M ^ 2) (y : ℤ) :
    Integrable (fun ω => height (X.N ω) (X.B ω) (X.physical s) y 0 -
        (X.physical s : ℝ) * rate X) X.law ∧
      ∫ ω, |height (X.N ω) (X.B ω) (X.physical s) y 0 - (X.physical s : ℝ) * rate X| ∂X.law ≤
        2 * M / X.d := by
  have hd := X.d_pos
  have hg : ∀ᵐ ω ∂X.law, good (X.N ω) := (depth_and_good X.clocks.1).2
  have e : (fun ω => (X.score 0 s 0 y ω - s * X.speed 0) / X.d) =ᵐ[X.law]
      fun ω => height (X.N ω) (X.B ω) (X.physical s) y 0 - (X.physical s : ℝ) * rate X :=
    hg.mono fun ω hn => (flat_dev X hs y hn).symm
  have i0 (z : ℤ) : Integrable (fun ω => X.score 0 s 0 z ω - s * X.speed 0) X.law :=
    (X.score_integrable Speed.lineInput 0 s 0 z).sub (integrable_const _)
  refine ⟨((i0 y).div_const _).congr e, ?_⟩
  have e1 := ((X.score_law Speed.lineInput 0 s 0 y).comp (u := fun x => |x - s * X.speed 0|)
    (by fun_prop)).integral_eq
  simp only [Function.comp_def] at e1
  rw [← integral_congr_ae (e.mono fun ω h => congrArg abs h)]
  simp only [abs_div, abs_of_pos hd]
  rw [integral_div, e1]
  refine div_le_div_of_nonneg_right ?_ hd.le
  have hR := integral_mono (i0 0).abs ((hi.div_const M).add (integrable_const M))
    fun ω => abs_le_sq_div hM (X.score 0 s 0 0 ω - s * X.speed 0)
  have hR' : ∫ ω, ((X.score 0 s 0 0 ω - s * X.speed 0) ^ 2 / M + M) ∂X.law =
      (∫ ω, (X.score 0 s 0 0 ω - s * X.speed 0) ^ 2 ∂X.law) / M + M := by
    rw [integral_add (hi.div_const M) (integrable_const M), integral_div, integral_const,
      probReal_univ, one_smul]
  have h2 : (∫ ω, (X.score 0 s 0 0 ω - s * X.speed 0) ^ 2 ∂X.law) / M ≤ M := by
    rw [div_le_iff₀ hM]
    exact h.trans_eq (by ring)
  calc _ ≤ _ := hR
    _ = _ := hR'
    _ ≤ _ := by linarith

variable (X) in
lemma physical_div {s : ℝ} (hs : 0 ≤ s) (j : ℕ) : X.physical (s / j) = X.physical s / j := by
  apply NNReal.coe_injective
  rw [NNReal.coe_div, NNReal.coe_natCast, physical_coe X hs, physical_coe X (by positivity)]
  ring

/-! ### The common start -/

/-- **The common start of L:mix-comparison.** -/
theorem commonStart_of (hg : UniformGap.{v}) (hd : UniformDisplacement.{v})
    (hdir : UniformDirections.{v}) : UniformCommonStart.{v} := by
  obtain ⟨v₁, c, C, s₀, hv, hc, hC, -, H⟩ := hdir
  let c' := min c v₁
  have hc' : 0 < c' := lt_min hc hv
  obtain ⟨κ, hκ, hsearch⟩ := wide_search.{v} hc' hC
  obtain ⟨M, c₁, C₁, hM, hc₁, hC₁, hdis⟩ := hd
  obtain ⟨s₁, hs₁, hscale⟩ := scale_common hg
  let f := min (c' / 2) 1
  have hf : 0 < f := lt_min (by positivity) one_pos
  have hf1 : f ≤ 1 := min_le_right _ _
  obtain ⟨s₂, -, hgrow⟩ := scale_grows hg (1 / f)
  obtain ⟨s₃, h₃⟩ := eventually_atTop.mp ((failure_small hκ 10).and
    (tendsto_sqrt_atTop.eventually_ge_atTop (max (max s₀ s₁) 1)))
  let K₀ := 1 + 32 / κ ^ 2
  refine ⟨f, 4 * ((C + 1) * K₀ / c') + 8 * M, max (max s₂ s₃) 1, hf, hf1, by positivity,
    le_max_right _ _, fun S _ X s A hs hA => ?_⟩
  have hs1 : 1 ≤ s := (le_max_right _ _).trans hs
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hA0 := hA.pos
  have hdp := X.d_pos
  obtain ⟨hfail, hsq⟩ := h₃ s ((le_max_right _ _).trans ((le_max_left _ _).trans hs))
  have q0 : s₀ ≤ √s := (le_max_left _ _).trans ((le_max_left _ _).trans hsq)
  have q1 : s₁ ≤ √s := (le_max_right _ _).trans ((le_max_left _ _).trans hsq)
  have q2 : 1 ≤ √s := (le_max_right _ _).trans hsq
  have hfA : 1 ≤ f * A ^ 2 := by
    have h1 := hgrow S X s A ((le_max_left _ _).trans ((le_max_left _ _).trans hs)) hA
    rw [div_le_iff₀ hf] at h1
    nlinarith [hA.1]
  let m := ⌊f * A ^ 2⌋₊
  have hmZ : ⌊f * A ^ 2⌋ = (m : ℤ) := (Int.natCast_floor_eq_floor (by positivity)).symm
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hfA)
  have hmle : (m : ℝ) ≤ f * A ^ 2 := Nat.floor_le (by positivity)
  rw [hmZ]
  refine ⟨by exact_mod_cast hm1, ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near q2 (one_lt_two : (1 : ℝ) < 2)
  have hn2' : √s / 2 ≤ 2 ^ n := by rw [pow_succ] at hn2; linarith
  have hdur : ∀ k ≤ n, √s ≤ s / (2 ^ k : ℕ) := fun k hk => by
    have h2k : ((2 ^ k : ℕ) : ℝ) ≤ √s := by
      push_cast
      exact (pow_le_pow_right₀ one_le_two hk).trans hn1
    rw [le_div_iff₀ (by positivity)]
    calc √s * (2 ^ k : ℕ) ≤ √s * √s := by gcongr
      _ = s := mul_self_sqrt hs0.le
  let t := X.physical s
  have steps : ∀ k : ℕ, ∃ (F : Bool → Catalogue × ℝ → ℤ × ℤ) (a : ℝ), k ≤ n → 0 < a ∧ a ≤ A ∧
      WideFacts X.law X.N X.B F (t / (2 ^ k : ℕ)) (rate X) (a ^ 2) (a / X.d) c' C ∧
        A ^ 2 ≤ (2 ^ k : ℕ) * a ^ 2 := fun k => by
    by_cases hk : k ≤ n
    · have hj : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hsk := hdur k hk
      have hk0 : 0 < s / (2 ^ k : ℕ) := by positivity
      obtain ⟨a, ha⟩ := hscale S X (s / (2 ^ k : ℕ)) (q1.trans hsk)
      obtain ⟨F, hF, hloc, h⟩ := H X.α X.pos (s / (2 ^ k : ℕ)) a (q0.trans hsk)
      have hi : IndepFun (fun p : S × (ℕ → ℝ) => (X.N p.1, X.B p.1)) (fun p => p.2 0)
          (X.law.prod coins) :=
        (coins_indep_clocks X.clocks).comp measurable_id (measurable_pi_apply 0)
      have w := wide_facts (v₁ := v₁) (c := c) (C := C) hk0.le X ha hF hloc
        (h (S × (ℕ → ℝ)) (withCoins X) (fun p => p.2 0) rfl (coins_scale ha) (coin_law 0) hi)
      rw [physical_div X hs0.le] at w
      exact ⟨_, a, fun _ => ⟨ha.pos, ha.mono hA hk0 (div_le_self hs0.le (by exact_mod_cast hj)), w,
        ha.pieces hj hA hs0⟩⟩
    · exact ⟨fun _ _ => 0, 0, fun h => absurd h hk⟩
  choose F a hF using steps
  obtain ⟨A₁, k, x, hA₁, hk, hx, hprob, hki, hkm, hends⟩ :=
    hsearch (F := F) (t := t) (v := rate X) (b := A / X.d) (w := fun k => a k ^ 2)
      (β := fun k => a k / X.d) (m := m) (n := n) X.clocks hm1 (fun k hk => by
        obtain ⟨h1, h2, h3, h4⟩ := hF k hk
        refine ⟨by positivity, by positivity, div_le_div_of_nonneg_right h2 hdp.le, h3, ?_⟩
        calc (m : ℝ) ≤ f * A ^ 2 := hmle
          _ ≤ c' / 2 * ((2 ^ k : ℕ) * a k ^ 2) :=
            mul_le_mul (min_le_left _ _) h4 (sq_nonneg _) (by positivity)
          _ = _ := by ring)
  obtain ⟨-, hdev⟩ := hdis S X s A hs1 hA
  obtain ⟨-, hsi, hsm⟩ := hdev s hs0.le le_rfl
  obtain ⟨i0, l0⟩ := flat_mean_all hs0.le (mul_pos hM hA0) hsi hsm 0
  obtain ⟨im, lm⟩ := flat_mean_all hs0.le (mul_pos hM hA0) hsi hsm m
  let e₀ := A / X.d / c' * (C + 1)
  have he₀ : 0 ≤ e₀ := by positivity
  obtain ⟨hDi, hDle⟩ := endCost_mean (P := X.law) (N := X.N) (M := X.B) (t := t) (m := m)
    (v := rate X) (a := e₀) he₀ i0 im l0 lm (f := fun p => (2 : ℝ) ^ k p)
    (fun p => by positivity) hki hkm A₁
  let G : S × (ℕ → ℝ) → ℝ := fun p => endCost X.N X.B t m (rate X) (e₀ * 2 ^ k p) p.1
  have hG0 : ∀ p, 0 ≤ X.d * G p := fun p => by
    simp only [G, endCost]
    positivity
  have hgood : ∀ᵐ ω ∂X.law, good (X.N ω) := (depth_and_good X.clocks.1).2
  obtain ⟨E, z, L, hE, hz, hL, hT, hmean, hrest⟩ := remove_coins (P := X.law) (Q := coins) hA₁ hG0
    (hDi.const_mul X.d) (G := fun ω => good (X.N ω))
    (T := fun ω z l => Reaches X t z 0 l (catOf X.N X.B ω) ∧ Reaches X t z m l (catOf X.N X.B ω))
    hgood (by
      filter_upwards [hgood] with ω hn u hu
      obtain ⟨e1, e2, e3, e4⟩ := hends (ω, u) hu hn
      have ec : A / X.d / c' * ((C + 1) * 2 ^ k (ω, u)) = e₀ * 2 ^ k (ω, u) := by
        simp only [e₀]
        ring
      rw [ec] at e3 e4
      exact ⟨x (ω, u), reaches_of hn e1 e3, reaches_of hn e2 e4⟩)
    (fun ω z l l' hl h => ⟨h.1.mono hl, h.2.mono hl⟩)
    (fun z L hL => (reaches_meas X t z 0 hL).inter (reaches_meas X t z m hL))
  refine ⟨E, z, L, hE, hz, hL, fun ω hω => ?_, hmean.trans ?_, hrest.trans ?_⟩
  · obtain ⟨hn, h0, hm⟩ := hT ω hω
    obtain ⟨p, hp, hp'⟩ := score_of hs0.le hn h0
    obtain ⟨q, hq, hq'⟩ := score_of hs0.le hn hm
    exact ⟨p, q, hp, hq, hp', hq'⟩
  · rw [integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hDle hdp.le
    have h2 : X.d * (2 * e₀ * K₀ + 2 * (2 * (M * A) / X.d)) =
        2 * (A / c' * (C + 1)) * K₀ + 4 * (M * A) := by
      simp only [e₀]
      field_simp
      ring
    calc _ ≤ 2 * (X.d * (2 * e₀ * K₀ + 2 * (2 * (M * A) / X.d))) :=
          mul_le_mul_of_nonneg_left h1 two_pos.le
      _ = _ := by rw [h2]; ring
  · have h1 : exp (-(κ * 2 ^ n)) ≤ exp (-(κ * (√s / 2))) := by gcongr
    linarith

end TetrominoDeposition.Mix.Comparison
