/-
Le Chen. Proof of L:mix-cuts: the tails of the reach and of the number of
pairs, the sizes for which the caps are below the scales at all radii used, and the gap of the
lists against the scale at an early radius. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearCuts.Read
public import TetrominoDeposition.Mix.NearCuts.Weight
public import TetrominoDeposition.Exchange.TimesRare

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Mix.NearCuts

open Ages (Diagram)
open Exchange

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {hor : ℕ → ℝ} {good : Set S}

/-- The tail of the sites reached from the lists. -/
lemma reach_tail {n : ℕ} {l : Ordered.Offers} (h1 : 1 ≤ X.α * hor n)
    (hl : StartsIn (X.α * hor n) l) {y : ℝ} (hy : 0 ≤ y) :
    X.law {ω | 31 * (X.α * hor n + y) <
      PriceSample.reachVal (X.N ω) (X.B ω) (hor n).toNNReal (hor n) l} ≤
        ENNReal.ofReal (300 * Real.exp (-2 * y)) := by
  have hα := X.pos
  set T := X.α * hor n with hT
  have hdiv : T / X.α = hor n := by rw [hT,mul_div_cancel_left₀ _ hα.ne']
  have key := CutWitness.cutSizes S X T y (by linarith) hy (by linarith) l hl
  have e : X.physical T = (hor n).toNNReal := by rw [Diagram.physical,hdiv]
  rw [hdiv,e] at key
  refine (measure_mono fun ω hω => ?_).trans
    ((ENNReal.ofReal_toReal (measure_ne_top X.law _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (key.trans ?_)))
  · exact fun h => absurd h.1 (not_le.2 hω)
  · have a : 1 + (T + y) ≤ Real.exp (T + y) := by linarith [Real.add_one_le_exp (T + y)]
    calc _ ≤ 300 * Real.exp (T + y) * Real.exp (-3 * (T + y)) := by gcongr
      _ = 300 * Real.exp (-2 * (T + y)) := by rw [mul_assoc,← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr 300 * Real.exp ?_; linarith

/-- The counted pairs of the family, with the horizon as a time. -/
lemma counted_iff {n : ℕ} {l : Ordered.Offers} (h0 : 0 ≤ hor n) {D : ℝ} {q : ℤ × ℤ} {ω : S} :
    (q,ω) ∈ ((stickyFamily X hor good).sample n l).counted D ↔ ω ∈ good ∧
      countedAtP (X.N ω) (X.B ω) (hor n).toNNReal ((hor n).toNNReal : ℝ)
        (stickySlack X.α hor n D) (stickySites X.α hor n D) (X.α : ℝ)⁻¹ l q.1 q.2 := by
  rw [Real.coe_toNNReal _ h0]
  exact Iff.rfl

lemma count_meas (hG : GoodSetP X.law X.N X.B hor good) {n : ℕ} (h0 : 0 ≤ hor n)
    (l : Ordered.Offers) (D : ℝ) :
    Measurable (((stickyFamily X hor good).sample n l).count D) :=
  measurable_measure_prodMk_right ((regular X hG h0 l).counted D)

/-- The tail of the number of pairs. -/
lemma count_tail (hG : GoodSetP X.law X.N X.B hor good) {n : ℕ} {l : Ordered.Offers}
    (h1 : 1 ≤ X.α * hor n) (hl : StartsIn (X.α * hor n) l) (D : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    X.law {ω | ENNReal.ofReal (200 * (X.α * hor n + y) ^ 4) <
      ((stickyFamily X hor good).sample n l).count D ω} ≤
        ENNReal.ofReal (300 * Real.exp (-2 * y)) := by
  have hα := X.pos
  have h0 : 0 ≤ hor n := (pos_of_mul_pos_right (by linarith) hα.le).le
  refine (measure_mono fun ω hω => ?_).trans (reach_tail X h1 hl hy)
  by_contra hr
  change ¬ 31 * (X.α * hor n + y) < _ at hr
  change ENNReal.ofReal _ < _ at hω
  refine absurd hω (not_lt.2 ?_)
  by_cases hg : ω ∈ good
  · have hr' := not_lt.1 hr
    have e := Real.coe_toNNReal _ h0
    refine le_trans (measure_mono fun q hq => ?_) (count_le (n := X.N ω) (b := X.B ω)
      (hor := (hor n).toNNReal) (l := l) (σ := stickySlack X.α hor n D)
      (ℓ := stickySites X.α hor n D) (c₀ := (X.α : ℝ)⁻¹) (hG.2.2.1 ω hg) (inv_pos.2 hα) h1
      (le_add_of_nonneg_right hy) (by rw [e,inv_mul_cancel_left₀ hα.ne']) (by rw [e]; exact hr'))
    exact ((counted_iff X h0).1 hq).2
  · have : {q : ℤ × ℤ | (q,ω) ∈ ((stickyFamily X hor good).sample n l).counted D} = ∅ := by
      ext q
      exact iff_of_false (fun h => hg h.1) (notMem_empty q)
    rw [Sample.count,this,measure_empty]
    exact zero_le

end OneDiagram

/-- All moments of the number of pairs are at most powers of the sticky horizon. -/
lemma count_moment {q : ℝ} (hq : 1 ≤ q) : ∃ B : ℝ, 0 < B ∧
    ∀ {S : Type*} [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ) (good : Set S),
      GoodSetP X.law X.N X.B hor good → ∀ (n : ℕ) (l : Ordered.Offers) (D : ℝ),
        1 ≤ X.α * hor n → StartsIn (X.α * hor n) l →
          ∫⁻ ω, ((stickyFamily X hor good).sample n l).count D ω ^ q ∂X.law ≤
            ENNReal.ofReal (B * (X.α * hor n) ^ (4 * q)) := by
  obtain ⟨B,hB,h⟩ := moment_of_tails hq
  refine ⟨B * 200 ^ q,by positivity,fun {S} _ X hor good hG n l D h1 hl => ?_⟩
  have h0 : 0 ≤ hor n := (pos_of_mul_pos_right (by linarith) X.pos.le).le
  refine (h X.law _ 200 (X.α * hor n) (count_meas X hG h0 l D) (by norm_num) h1
    fun y hy => count_tail X hG h1 hl D hy).trans_eq ?_
  rw [mul_assoc]

/-- The caps are below the scale at each radius from n^ξ on, up to the horizon n^C₀. -/
lemma caps_room (hs : UniformScale.{v}) {C₀ D ξ : ℝ} (t : ℝ) (hC : 0 ≤ C₀) (hD : 0 ≤ D)
    (hξ : 0 < ξ) : ∀ᶠ n : ℕ in atTop, ∀ N : ℝ, (n : ℝ) ≤ N → N ≤ (n : ℝ) ^ C₀ →
      ∀ r : ℝ, (n : ℝ) ^ ξ ≤ r → t ≤ r ∧ 0 ≤ Real.log (2 + N) ^ D ∧
        ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ), IsScale X r A →
          Real.log (2 + N) ^ D ≤ A ∧ A ^ 2 ≤ r := by
  obtain ⟨c,q,s₀,hc,hq,h1,hs⟩ := hs
  have hξq : 0 < ξ * q := by positivity
  obtain ⟨M,hM,hlog⟩ := log_power D (half_pos hξq)
  filter_upwards [hlog,const_power ((C₀ + 1) ^ D * M / c) (half_pos hξq),const_power t hξ,
    const_power s₀ hξ,eventually_ge_atTop 3] with n h2 h3 h4 h5 h6
  intro N hnN hNn r hr
  have n3 : (3 : ℝ) ≤ n := by exact_mod_cast h6
  have n0 : (0 : ℝ) < n := by linarith
  have hr0 : 0 < r := (Real.rpow_pos_of_pos n0 _).trans_le hr
  have hl0 : 0 ≤ Real.log (2 + N) := Real.log_nonneg (by linarith)
  refine ⟨h4.trans hr,Real.rpow_nonneg hl0 _,fun S _ X A hA => ?_⟩
  obtain ⟨h7,h8⟩ := (hs S X r (h5.trans hr)).2 A hA
  have hA0 : 0 ≤ A := by linarith [hA.1]
  refine ⟨?_,(pow_le_pow_left₀ hA0 h8 2).trans_eq (Real.sq_sqrt hr0.le)⟩
  have hx : 1 ≤ (n : ℝ) ^ C₀ := Real.one_le_rpow (by linarith) hC
  have hN : 2 + N ≤ (n : ℝ) ^ (C₀ + 1) := by
    rw [Real.rpow_add n0,Real.rpow_one]
    nlinarith
  have hl : Real.log (2 + N) ≤ (C₀ + 1) * Real.log (2 + n) := by
    refine (Real.log_le_log (by linarith) hN).trans ?_
    rw [Real.log_rpow n0]
    gcongr
    linarith
  have hl1 : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by linarith)
  calc Real.log (2 + N) ^ D ≤ ((C₀ + 1) * Real.log (2 + n)) ^ D := by gcongr
    _ = (C₀ + 1) ^ D * Real.log (2 + n) ^ D := Real.mul_rpow (by linarith) hl1
    _ ≤ (C₀ + 1) ^ D * (M * (n : ℝ) ^ (ξ * q / 2)) := by gcongr
    _ = c * ((C₀ + 1) ^ D * M / c * (n : ℝ) ^ (ξ * q / 2)) := by field_simp
    _ ≤ c * ((n : ℝ) ^ (ξ * q / 2) * (n : ℝ) ^ (ξ * q / 2)) := by gcongr
    _ = c * ((n : ℝ) ^ ξ) ^ q := by
      rw [← Real.rpow_add n0,add_halves,Real.rpow_mul n0.le]
    _ ≤ c * r ^ q := by gcongr
    _ ≤ A := h7

/-- The gap of the lists is larger than L A_r² at each radius r ≤ n^(1-u/2), if g ≤ a u/2. -/
lemma gap_room {a b R t₀ : ℝ} (h : PowerRatioWith.{v} a b R t₀) {u c₀ L : ℝ} (hu : 0 < u)
    (hc : 0 < c₀) : ∀ᶠ n : ℕ in atTop, ∀ (S : Type v) [MeasurableSpace S]
      (X : Diagram S) (r B A g : ℝ), t₀ ≤ r → r ≤ (n : ℝ) ^ (1 - u / 2) → IsScale X r B →
        IsScale X n A → g ≤ a * u / 2 → L * B ^ 2 < c₀ * (n : ℝ) ^ (-g) * A ^ 2 := by
  obtain ⟨ha,-,-,hR,ht,h⟩ := h
  have hau : 0 < a * u / 2 := by positivity
  filter_upwards [const_power ((L + 1) * R ^ 2 / c₀) hau,eventually_ge_atTop 1] with n h1 h2
  intro S _ X r B A g hr hrn hB hA hg
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h2
  have n0 : (0 : ℝ) < n := by linarith
  have r0 : 0 < r := by linarith
  have hrn' : r ≤ n := hrn.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le n1 (show 1 - u / 2 ≤ 1 by linarith))
  have B0 : 0 < B := by linarith [hB.1]
  have h3 := (h S X r n B A hr hrn' hB hA).1
  have h4 : (n : ℝ) ^ (u / 2) ≤ n / r := by
    rw [le_div_iff₀ r0]
    calc _ ≤ (n : ℝ) ^ (u / 2) * (n : ℝ) ^ (1 - u / 2) := by gcongr
      _ = n := by rw [← Real.rpow_add n0]; ring_nf; exact Real.rpow_one _
  have h5 : (n : ℝ) ^ (a * u / 2) * B ≤ R * A := by
    have e : (n : ℝ) ^ (a * u / 2) = ((n : ℝ) ^ (u / 2)) ^ a := by
      rw [← Real.rpow_mul n0.le]; congr 1; ring
    have h6 : ((n : ℝ) ^ (u / 2)) ^ a / R ≤ A / B := le_trans (by gcongr) h3
    rw [div_le_div_iff₀ (by linarith) B0] at h6
    rw [e]; linarith
  set y := (n : ℝ) ^ (a * u / 2) with hy
  have y0 : 0 < y := by positivity
  have h7 : y ^ 2 * B ^ 2 ≤ R ^ 2 * A ^ 2 := by
    rw [← mul_pow,← mul_pow]; exact pow_le_pow_left₀ (by positivity) h5 2
  have h8 : 1 ≤ (n : ℝ) ^ (-g) * y := by
    rw [hy,← Real.rpow_add n0]
    exact Real.one_le_rpow n1 (by linarith)
  have R0 : 0 < R ^ 2 := by positivity
  rw [div_le_iff₀ hc] at h1
  have h9 : (L + 1) * B ^ 2 * R ^ 2 ≤ c₀ * (n : ℝ) ^ (-g) * A ^ 2 * R ^ 2 := by
    calc (L + 1) * B ^ 2 * R ^ 2 = (L + 1) * R ^ 2 * B ^ 2 := by ring
      _ ≤ y * c₀ * B ^ 2 := by gcongr
      _ ≤ y * c₀ * B ^ 2 * ((n : ℝ) ^ (-g) * y) := le_mul_of_one_le_right (by positivity) h8
      _ = c₀ * (n : ℝ) ^ (-g) * (y ^ 2 * B ^ 2) := by ring
      _ ≤ c₀ * (n : ℝ) ^ (-g) * (R ^ 2 * A ^ 2) := by gcongr
      _ = _ := by ring
  have h10 := le_of_mul_le_mul_right h9 R0
  nlinarith [pow_pos B0 2]

/-- The bound for the reach is below any power. -/
lemma exp_room (J : ℝ) : ∀ᶠ n : ℕ in atTop, 300 * Real.exp (-2 * n) ≤ (n : ℝ) ^ (-J) := by
  have h := ((isLittleO_exp_neg_mul_rpow_atTop (show (0 : ℝ) < 2 by norm_num) (-J)).bound
    (show (0 : ℝ) < 1 / 300 by norm_num))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (by positivity)] at hn
  linarith

end TetrominoDeposition.Mix.NearCuts
