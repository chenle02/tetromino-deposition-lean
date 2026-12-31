/-
Le Chen. The weighted increments of the excess functions from the three contact estimates.
Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementEvents
public import TetrominoDeposition.Cell.PriceMomentsClosure
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory Asymptotics

open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

universe u

namespace IncrementSupply

/-! ### The dyadic series -/

lemma series_bound {c β γ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hγ : γ < β) (B : ℝ) {K : ℝ}
    (hK : 0 ≤ K) : ∃ D : ℝ, 0 < D ∧ ∀ l : ℕ,
      (8:ℝ)^l * (Real.exp (-c * (2:ℝ)^((l:ℝ) * β)) * Real.exp (B * (K * 2^l)^γ)) ≤ D := by
  have h1 := (isLittleO_log_rpow_atTop hβ).def (show 0 < c/6 by positivity)
  have h2 : ∀ᶠ x : ℝ in atTop, x^γ ≤ c/(2*(|B| * K^γ + 1)) * x^β := by
    have hδ : 0 < c/(2*(|B| * K^γ + 1)) := by positivity
    filter_upwards [(tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).eventually_lt_const hδ,
      eventually_gt_atTop 0] with x h0 hx
    calc x^γ = x^(-(β-γ)) * x^β := by rw [← Real.rpow_add hx]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h0.le (Real.rpow_nonneg hx.le β)
  have hr : Tendsto (fun l : ℕ => (2:ℝ)^l) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hev : ∀ᶠ l : ℕ in atTop,
      (8:ℝ)^l * (Real.exp (-c * (2:ℝ)^((l:ℝ) * β)) * Real.exp (B * (K * 2^l)^γ)) ≤ 1 := by
    filter_upwards [hr.eventually h1, hr.eventually h2] with l a b
    have hp : (0:ℝ) < 2^l := by positivity
    have e1 : (2:ℝ)^((l:ℝ) * β) = ((2:ℝ)^l)^β := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have e2 : (8:ℝ)^l = Real.exp (3 * Real.log (2^l)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hp, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
        Real.rpow_natCast, ← pow_mul, mul_comm l 3, pow_mul]
      norm_num
    have hx : 0 ≤ ((2:ℝ)^l)^β := by positivity
    have hy : 0 ≤ ((2:ℝ)^l)^γ := by positivity
    rw [Real.norm_of_nonneg hx] at a
    have hq : 0 ≤ |B| * K^γ := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hK _)
    have b' : B * (K * 2^l)^γ ≤ c/2 * ((2:ℝ)^l)^β := by
      rw [Real.mul_rpow hK hp.le]
      calc B * (K^γ * ((2:ℝ)^l)^γ) ≤ (|B| * K^γ + 1) * ((2:ℝ)^l)^γ := by
            have := mul_le_mul_of_nonneg_right (le_abs_self B)
              (mul_nonneg (Real.rpow_nonneg hK γ) hy)
            nlinarith
        _ ≤ (|B| * K^γ + 1) * (c/(2*(|B| * K^γ + 1)) * ((2:ℝ)^l)^β) :=
            mul_le_mul_of_nonneg_left b (by linarith)
        _ = c/2 * ((2:ℝ)^l)^β := by field_simp
    have a' := (le_abs_self _).trans a
    rw [e1, e2, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    linarith
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  let f := fun l : ℕ =>
    (8:ℝ)^l * (Real.exp (-c * (2:ℝ)^((l:ℝ) * β)) * Real.exp (B * (K * 2^l)^γ))
  have hf : ∀ l, 0 ≤ f l := fun l => by positivity
  refine ⟨1 + ∑ l ∈ Finset.range J, f l,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun l _ => hf l), fun l => ?_⟩
  by_cases hl : l < J
  · have := Finset.single_le_sum (fun l _ => hf l) (Finset.mem_range.mpr hl)
    change f l ≤ _
    linarith
  · have := Finset.sum_nonneg (s := Finset.range J) fun l _ => hf l
    have := hJ l (not_lt.mp hl)
    linarith

lemma sum_halves : ∑' m : ℕ, ENNReal.ofReal ((1/2:ℝ)^m) = 2 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) summable_geometric_two,
    tsum_geometric_two]
  exact ENNReal.ofReal_ofNat 2

/-! ### Larger allowances -/

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma count_mono (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (p : ℕ) {c c' : ℝ} (hc : c ≤ c') :
    contactCount P N M t y p c ≤ contactCount P N M t y p c' := by
  refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => lintegral_mono_ae ?_
  have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
  filter_upwards [search_event h.1] with ω hω
  have hsub : ∀ {x : WithBot ℝ}, ((best (N ω) (marks (M ω)) t y a - c : ℝ) : WithBot ℝ) ≤ x →
      ((best (N ω) (marks (M ω)) t y a - c' : ℝ) : WithBot ℝ) ≤ x := fun hx =>
    (WithBot.coe_le_coe.mpr (by linarith)).trans hx
  by_cases hC : ω ∈ {ω | Contact (N ω) (marks (M ω)) t s.toNNReal y a c}
  · have hC' : ω ∈ {ω | Contact (N ω) (marks (M ω)) t s.toNNReal y a c'} :=
      ⟨hsub hC.1, hsub hC.2⟩
    rw [indicator_of_mem hC, indicator_of_mem hC']
    exact Nat.cast_le.mpr (ncard_le_ncard (fun i hi => hsub hi)
      (Competition.near_finite hω.1 hst (marks (M ω)) y a c'))
  · rw [indicator_of_notMem hC]
    exact bot_le

/-- The weighted time integrals of the gain, in terms of J_p and the rough times. -/
lemma weighted_paid (h : MarkedClocks α P N M) (t : Time) (n : ℕ) (hn : 1 ≤ n) (p : ℕ) :
    ∑' a : ℤ, weight p a * ∫⁻ s in Ioc (0:ℝ) (t:ℝ), ∫⁻ ω,
        Competition.lineGain (N ω) (M ω) t s.toNNReal n a ∂P ≤
      6 * contactTime P N M t n p 4 + ∑' m : ℕ, 12 * 2^m * roughTime P N M t n p (2^m) := by
  refine (tsum_le_tsum fun a => mul_le_mul_right
    (Competition.gain_paid h t (n:ℤ) (by exact_mod_cast hn) a) _).trans (le_of_eq ?_)
  simp only [mul_add, tsum_add, contactTime, roughTime, ← ENNReal.tsum_mul_left]
  congr 1
  · exact tsum_congr fun a => by ring
  · rw [tsum_comm]
    exact tsum_congr fun m => tsum_congr fun a => by ring

lemma scale_nonneg (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (t : Time) (n p : ℕ) :
    0 ≤ FlatIncrements.scale P N M t n p :=
  Real.rpow_nonneg (integral_nonneg fun ω => by positivity) _

end IncrementSupply

open IncrementSupply FlatIncrements

/-- T:fixed-space, E:fixed-weight from the three named contact estimates. -/
theorem incrementSupply : IncrementSupply.{u} := by
  intro α _ hpriced hpaired hrough
  obtain ⟨l₁, C₁, _, _, H₁⟩ := hpriced
  obtain ⟨l₂, C₂, h₂, h₂', H₂⟩ := hpaired
  -- the book's ω below λ
  obtain ⟨c, C₃, hc, H₃⟩ := hrough (l₂/2) (by linarith) (by linarith)
  let K₁ := fun p => max (C₁ p) 1
  let K₂ := fun p => max (C₂ p) 1
  let K₃ := fun p => max (C₃ p) 1
  have k1 : ∀ p, 1 ≤ K₁ p := fun p => le_max_right _ _
  have k2 : ∀ p, 1 ≤ K₂ p := fun p => le_max_right _ _
  have k3 : ∀ p, 1 ≤ K₃ p := fun p => le_max_right _ _
  choose D hD hS using fun p => series_bound (c := c) (β := 1 - l₂/2) (γ := 1 - l₂) hc
    (by linarith) (by linarith) (K₂ p) (zero_le_one.trans (k3 p))
  let E := fun p => D p * K₂ p / c^2
  have hE : ∀ p, 0 ≤ E p := fun p => by have := k2 p; have := hD p; positivity
  refine ⟨fun p => 6 * (K₁ p * Real.exp (K₁ p * 4^(1-l₁))) + 48 * (K₃ p * E p), ?_⟩
  intro Ω _ P _ N M h t ht n hn p g
  set T := scale P N M t n p
  have hT : 0 ≤ T := scale_nonneg P N M t n p
  have hsign : ∀ a : ℤ, excess P N M t n a ≤ excess P N M t (n+1) a := fun a => by
    have := ((priceMoments.{u}).2 α Ω P N M h t (n:ℤ) (by exact_mod_cast hn)).2.2.1 a
    exact sub_nonneg.mp this
  have hg : ∀ a, 0 ≤ g a := fun a =>
    mul_nonneg (by positivity) (sub_nonneg.mpr (hsign a))
  -- bounded levels of Y
  have b1 : contactTime P N M t n p 4 ≤ ENNReal.ofReal (K₁ p * Real.exp (K₁ p * 4^(1-l₁)) * T) := by
    refine (H₁ Ω P N M h t ht n hn p 4 (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hk : C₁ p ≤ K₁ p := le_max_left _ _
    have hx : (0:ℝ) ≤ 4^(1-l₁) := by positivity
    have he : Real.exp (C₁ p * 4^(1-l₁)) ≤ Real.exp (K₁ p * 4^(1-l₁)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hx)
    calc _ ≤ K₁ p * T * Real.exp (K₁ p * 4^(1-l₁)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hk hT) he (Real.exp_nonneg _)
            (mul_nonneg (zero_le_one.trans (k1 p)) hT)
      _ = _ := by ring
  -- one rough level, one larger allowance
  have b2 : ∀ m l : ℕ, 2^m * (if c * 2^m ≤ 2^l then
      ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1 - l₂/2)))) *
        contactCount P N M t n p (C₃ p * 2^l) else 0) ≤
      ENNReal.ofReal ((1/2:ℝ)^m) * (ENNReal.ofReal ((1/2:ℝ)^l) * ENNReal.ofReal (E p * T)) := by
    intro m l
    split_ifs with hml
    swap
    · rw [mul_zero]; exact bot_le
    have h2l : (1:ℝ) ≤ 2^l := one_le_pow₀ (by norm_num)
    have hal : 1 ≤ K₃ p * 2^l := one_le_mul_of_one_le_of_one_le (k3 p) h2l
    have hq : contactCount P N M t n p (C₃ p * 2^l) ≤
        ENNReal.ofReal (K₂ p * T * Real.exp (K₂ p * (K₃ p * 2^l)^(1-l₂))) := by
      refine (count_mono h t n p (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))).trans
        ((H₂ Ω P N M h t ht n hn p _ hal).trans (ENNReal.ofReal_le_ofReal ?_))
      have hk : C₂ p ≤ K₂ p := le_max_left _ _
      exact mul_le_mul (mul_le_mul_of_nonneg_right hk hT) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (zero_le_one.trans hal) _)))
        (Real.exp_nonneg _) (mul_nonneg (zero_le_one.trans (k2 p)) hT)
    refine (mul_le_mul_right (mul_le_mul_right hq _) _).trans ?_
    have e2 : (2:ℝ≥0∞)^m = ENNReal.ofReal (2^m) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [e2, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs := hS p l
    set X := Real.exp (-c * (2:ℝ)^((l:ℝ) * (1 - l₂/2))) *
      Real.exp (K₂ p * (K₃ p * 2^l)^(1-l₂))
    have hX : 0 ≤ X := by positivity
    -- 2^m ≤ 2^(-m) 4^l / c²
    have hm : (2:ℝ)^m ≤ (1/2)^m * ((1/2)^l * 8^l / c^2) := by
      have h4 : (c * 2^m)^2 ≤ ((2:ℝ)^l)^2 := pow_le_pow_left₀ (by positivity) hml 2
      have e3 : ((1/2:ℝ)^l * 8^l) = ((2:ℝ)^l)^2 := by
        rw [← mul_pow, ← pow_mul, mul_comm l 2, pow_mul]; norm_num
      have e4 : (2:ℝ)^m = (1/2)^m * (2^m)^2 := by
        rw [sq, ← mul_assoc, ← mul_pow]; norm_num
      rw [e3]
      calc (2:ℝ)^m = (1/2)^m * (2^m)^2 := e4
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [le_div_iff₀ (by positivity)]
          nlinarith
    have hKT : 0 ≤ K₂ p * T := mul_nonneg (zero_le_one.trans (k2 p)) hT
    calc 2^m * (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1 - l₂/2))) *
          (K₂ p * T * Real.exp (K₂ p * (K₃ p * 2^l)^(1-l₂)))) = 2^m * (X * (K₂ p * T)) := by
          simp only [X]; ring
      _ ≤ (1/2)^m * ((1/2)^l * 8^l / c^2) * (X * (K₂ p * T)) :=
          mul_le_mul_of_nonneg_right hm (mul_nonneg hX hKT)
      _ = (1/2)^m * (1/2)^l / c^2 * (K₂ p * T) * (8^l * X) := by ring
      _ ≤ (1/2)^m * (1/2)^l / c^2 * (K₂ p * T) * D p :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (1/2)^m * ((1/2)^l * (E p * T)) := by simp only [E]; ring
  -- the sum over the levels
  have b3 : ∑' m : ℕ, 12 * 2^m * roughTime P N M t n p (2^m) ≤
      ENNReal.ofReal (48 * (K₃ p * E p) * T) := by
    calc _ ≤ ∑' m : ℕ, 12 * ENNReal.ofReal (K₃ p) * (ENNReal.ofReal ((1/2:ℝ)^m) *
          (2 * ENNReal.ofReal (E p * T))) := by
          refine tsum_le_tsum fun m => ?_
          refine (mul_le_mul_right ((H₃ Ω P N M h t ht n hn p m).trans (mul_le_mul_left
            (ENNReal.ofReal_le_ofReal (le_max_left (C₃ p) 1)) _)) _).trans ?_
          rw [show ∀ x y z : ℝ≥0∞, 12 * x * (y * z) = 12 * y * (x * z) from fun x y z => by ring]
          refine mul_le_mul_right ?_ _
          rw [← ENNReal.tsum_mul_left]
          refine (tsum_le_tsum fun l => b2 m l).trans (le_of_eq ?_)
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sum_halves]
      _ = 48 * (ENNReal.ofReal (K₃ p) * ENNReal.ofReal (E p * T)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sum_halves]; ring
      _ = _ := by
          rw [← ENNReal.ofReal_mul (zero_le_one.trans (k3 p)),
            show (48:ℝ≥0∞) = ENNReal.ofReal 48 from (ENNReal.ofReal_ofNat 48).symm,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hE' := hE p
  have hk1 := zero_le_one.trans (k1 p)
  have hk3 := zero_le_one.trans (k3 p)
  set C := 6 * (K₁ p * Real.exp (K₁ p * 4^(1-l₁))) + 48 * (K₃ p * E p)
  have hC : 0 ≤ C := by positivity
  have total : ∑' a : ℤ, ENNReal.ofReal (g a) ≤ ENNReal.ofReal (C * T) := by
    have hα : (intensity α true : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_one_iff.mpr α.property.2
    calc _ ≤ ∑' a : ℤ, weight p a * ∫⁻ s in Ioc (0:ℝ) (t:ℝ), ∫⁻ ω,
            Competition.lineGain (N ω) (M ω) t s.toNNReal n a ∂P := by
          refine tsum_le_tsum fun a => ?_
          rw [ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right ((Competition.excess_gain h t n hn a).trans
            (mul_le_of_le_one_left' hα)) _
      _ ≤ _ := weighted_paid h t n hn p
      _ ≤ 6 * ENNReal.ofReal (K₁ p * Real.exp (K₁ p * 4^(1-l₁)) * T) +
            ENNReal.ofReal (48 * (K₃ p * E p) * T) :=
          add_le_add (mul_le_mul_right b1 _) b3
      _ = _ := by
          rw [show (6:ℝ≥0∞) = ENNReal.ofReal 6 from (ENNReal.ofReal_ofNat 6).symm,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; simp only [C]; ring
  have hfin : ∀ F : Finset ℤ, ∑ a ∈ F, g a ≤ C * T := fun F => by
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hT)).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => hg a]
    exact (sum_le_tsum F).trans total
  exact ⟨hsign, summable_of_sum_le hg hfin, Real.tsum_le_of_sum_le hg hfin⟩

end TetrominoDeposition.Cell
