/-
Le Chen. Proof of `LowerScoresSupplyEvery`, sixth part: joining blocks of
time. The exponential moment over one more block costs at most the factor C m Z_m(θ), because
the block starts at one of the sites that some path reaches, and the far ones weigh almost
nothing. This gives (E:mix-n-f07-1) of L:mix-n-f07. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ScoreStay
public import TetrominoDeposition.Mix.LowerScoresEveryTarget
public import TetrominoDeposition.Speed.AffineTails.LTClock
public import TetrominoDeposition.Ages.SlabSuffix
public import TetrominoDeposition.Ages.SlabLaw
public import TetrominoDeposition.Ages.PinnedInputRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Ages Ages.Diagram

universe v

section Sums

/-- Terms at most z, and at most 5 exp(-(n - J)) from J on. -/
lemma nat_sum {g : ℕ → ℝ≥0∞} {z : ℝ≥0∞} {J : ℕ} (h₁ : ∀ n, g n ≤ z)
    (h₂ : ∀ n, J ≤ n → g n ≤ ENNReal.ofReal (5 * Real.exp (-((n:ℝ) - J)))) :
    ∑' n, g n ≤ J * z + ENNReal.ofReal 10 := by
  let q := Real.exp (-1)
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q ≤ 1/2 := by
    change Real.exp (-1) ≤ 1/2
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  have geo : HasSum (fun n : ℕ => 5 * q^n) (5 * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one q0.le (by linarith)).mul_left _
  have inv : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := J)]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun i _ => h₁ i).trans_eq ?_
    simp
  · calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (5 * q^n) := by
          refine tsum_le_tsum fun n => (h₂ (n+J) (Nat.le_add_left _ _)).trans_eq ?_
          rw [← Real.exp_natCast_mul]
          congr 3
          push_cast; ring
      _ = ENNReal.ofReal (5 * (1 - q)⁻¹) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) geo.summable, geo.tsum_eq]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- The same over the integers. -/
lemma int_sum {f : ℤ → ℝ≥0∞} {z : ℝ≥0∞} {J : ℕ} (h₁ : ∀ x, f x ≤ z)
    (h₂ : ∀ x : ℤ, J ≤ x.natAbs → f x ≤ ENNReal.ofReal (5 * Real.exp (-((x.natAbs:ℝ) - J)))) :
    ∑' x, f x ≤ 2 * (J * z + ENNReal.ofReal 10) := by
  rw [tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable, two_mul]
  refine add_le_add (nat_sum (fun n => h₁ _) fun n hn => ?_)
    (nat_sum (fun n => h₁ _) fun n hn => ?_)
  · simpa using h₂ n (by simpa using hn)
  · have e : (-((n:ℤ) + 1)).natAbs = n + 1 := by omega
    refine (h₂ _ (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [e]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    push_cast; linarith

end Sums

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The centred value of a path with k rewards in duration r. -/
def valueAt (r : ℝ) (k : ℤ) : ℝ := X.d * k - X.drift * r

lemma value_inj (r : ℝ) : Injective (valueAt X r) := by
  intro i j h
  have : X.d * (i:ℝ) = X.d * j := by simpa [valueAt] using h
  exact_mod_cast mul_left_cancel₀ X.d_pos.ne' this

/-- The best path of the slab (a,a+r] from x to 0 has k rewards. -/
def pathEvent (a r : ℝ) (x k : ℤ) : Set S :=
  {ω | ∃ b, X.HasScore a r 0 x 0 ω b ∧ b = valueAt X r k}

/-- The expected weight of the starts of one block. -/
def startWeight (θ r : ℝ) (x : ℤ) : ℝ≥0∞ :=
  ∑' k : ℤ, ENNReal.ofReal (Real.exp (θ * valueAt X r k)) * X.law (pathEvent X 0 r x k)

/-- The exponential moment as an extended number. -/
def expMean (θ p : ℝ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X.score 0 p 0 0 ω)) ∂X.law

lemma expMean_eq {θ p : ℝ} (hp : 0 ≤ p) :
    expMean X θ p = ENNReal.ofReal (∫ ω, Real.exp (θ * X.score 0 p 0 0 ω) ∂X.law) :=
  (ofReal_integral_eq_lintegral_ofReal (score_exp X hp θ)
    (.of_forall fun _ => (Real.exp_pos _).le)).symm

/-- One path event of the last block and the score before it are independent. -/
lemma block_product {θ p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (x k : ℤ) :
    ∫⁻ ω, (pathEvent X p r x k).indicator
      (fun ω => ENNReal.ofReal (Real.exp (θ * X.score 0 p 0 x ω))) ω ∂X.law =
        X.law (pathEvent X 0 r x k) * expMean X θ p := by
  have hk : X.KernelInput := Speed.AffineTails.kernelInput_of_model X Speed.lineInput.{v}
  have cut := X.clock_cut Speed.lineInput.{v} p
  obtain ⟨g,mg,eg⟩ := (X.past_sees Speed.lineInput.{v} le_rfl hp (zero_add p).le).score_reader
    hk le_rfl hp 0 x
  obtain ⟨U,mU,eU⟩ := (X.future_sees Speed.lineInput.{v} hk hp le_rfl r).test hk hp hr 0 x 0
    (fun b => b = valueAt X r k)
  let F : ClockField → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (θ * g y))
  let I : ClockField → ℝ≥0∞ := U.indicator 1
  have mF : Measurable F := by fun_prop
  have mI : Measurable I := measurable_one.indicator mU
  have law : X.law (pathEvent X p r x k) = X.law (pathEvent X 0 r x k) := by
    have h := slab_test_law hk hp hr 0 x 0 (fun b => b = valueAt X r k)
    rw [add_zero] at h
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  have mean : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X.score 0 p 0 x ω)) ∂X.law = expMean X θ p :=
    ((X.score_law Speed.lineInput.{v} 0 p 0 x).comp
      (show Measurable fun q : ℝ => ENNReal.ofReal (Real.exp (θ * q)) by fun_prop)).lintegral_eq
  calc _ = ∫⁻ ω, (I (X.future p ω)) * F (X.past p ω) ∂X.law := by
        refine lintegral_congr_ae ?_
        filter_upwards [eg,eU] with ω h₁ h₂
        have h₂ : ω ∈ pathEvent X p r x k ↔ X.future p ω ∈ U := h₂
        by_cases h : ω ∈ pathEvent X p r x k
        · rw [indicator_of_mem h]
          simp only [I, F, indicator_of_mem (h₂.mp h), Pi.one_apply, one_mul]
          rw [h₁]; rfl
        · rw [indicator_of_notMem h]
          simp only [I, indicator_of_notMem fun k => h (h₂.mpr k), zero_mul]
    _ = (∫⁻ ω, I (X.future p ω) ∂X.law) * ∫⁻ ω, F (X.past p ω) ∂X.law :=
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (mI.comp cut.2.1) (mF.comp cut.1)
          (cut.2.2.symm.comp mI mF)
    _ = _ := by
        congr 1
        · rw [← law]
          exact (lintegral_indicator_one (cut.2.1 mU)).trans (measure_congr eU).symm
        · rw [← mean]
          refine lintegral_congr_ae ?_
          filter_upwards [eg] with ω h
          rw [h]; rfl

/-- **One more block.** -/
theorem join_block {θ p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    expMean X θ (p + r) ≤ (∑' x, startWeight X θ r x) * expMean X θ p := by
  have hk : X.KernelInput := Speed.AffineTails.kernelInput_of_model X Speed.lineInput.{v}
  let T (x k : ℤ) (ω : S) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ * valueAt X r k)) *
    (pathEvent X p r x k).indicator
      (fun ω => ENNReal.ofReal (Real.exp (θ * X.score 0 p 0 x ω))) ω
  have mT (x k : ℤ) : AEMeasurable (T x k) X.law := by
    refine AEMeasurable.const_mul (AEMeasurable.indicator₀ ?_ ?_) _
    · exact (show Measurable fun q : ℝ => ENNReal.ofReal (Real.exp (θ * q)) by
        fun_prop).comp_aemeasurable
          (X.score_integrable Speed.lineInput.{v} 0 p 0 x).aestronglyMeasurable.aemeasurable
    · exact ((X.future_sees Speed.lineInput.{v} hk hp le_rfl r).test hk hp hr 0 x 0
        (fun b => b = valueAt X r k)).nullSet (X.clock_cut Speed.lineInput.{v} p).2.1
  calc _ ≤ ∫⁻ ω, ∑' x, ∑' k, T x k ω ∂X.law := by
        refine lintegral_mono_ae ?_
        filter_upwards [search_event X.clocks.1] with ω hω
        obtain ⟨x,q,hq,e⟩ := score_cut hω.1 hω.2 le_rfl hp hr 0 0
        rw [zero_add] at hq
        obtain ⟨k,hk',eq⟩ := id hq
        have ev : q = valueAt X r k := by rw [eq]; simp [valueAt]
        refine le_trans (le_of_eq ?_) ((le_tsum (fun k => T x k ω) k).trans
          (le_tsum (fun x => ∑' k, T x k ω) x))
        simp only [T]
        rw [indicator_of_mem (show ω ∈ pathEvent X p r x k from ⟨q,hq,ev⟩),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ev, ← e]
        congr 2; ring
    _ = ∑' x, ∑' k, ∫⁻ ω, T x k ω ∂X.law := by
        rw [lintegral_tsum fun x => AEMeasurable.tsum fun k => mT x k]
        exact tsum_congr fun x => lintegral_tsum fun k => mT x k
    _ = _ := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun x => ?_
        rw [startWeight, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun k => ?_
        simp only [T]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, block_product X hp hr, mul_assoc]

/-- The weight of a start is the exponential moment on the event that a path starts there. -/
lemma start_le {θ r : ℝ} (hθ : 0 ≤ θ) (hr : 0 ≤ r) (x : ℤ) : startWeight X θ r x ≤
    ∫⁻ ω in {ω | ∃ b, X.HasScore 0 r 0 x 0 ω b},
      ENNReal.ofReal (Real.exp (θ * X.score 0 r 0 0 ω)) ∂X.law := by
  have hk : X.KernelInput := Speed.AffineTails.kernelInput_of_model X Speed.lineInput.{v}
  have nE (k : ℤ) : NullMeasurableSet (pathEvent X 0 r x k) X.law :=
    ((X.past_sees Speed.lineInput.{v} le_rfl hr (zero_add r).le).test hk le_rfl hr 0 x 0
      (fun b => b = valueAt X r k)).nullSet (X.clock_cut Speed.lineInput.{v} r).1
  refine le_trans ?_ (lintegral_indicator_le _ _)
  calc _ = ∫⁻ ω, ∑' k, (pathEvent X 0 r x k).indicator
        (fun _ => ENNReal.ofReal (Real.exp (θ * valueAt X r k))) ω ∂X.law := by
        rw [lintegral_tsum fun k => aemeasurable_const.indicator₀ (nE k)]
        exact tsum_congr fun k => (lintegral_indicator_const₀ (nE k) _).symm
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [search_event X.clocks.1] with ω hω
        by_cases h : ∃ b, X.HasScore 0 r 0 x 0 ω b
        · obtain ⟨b,hb⟩ := h
          obtain ⟨k,-,eq⟩ := id hb
          have ev : b = valueAt X r k := by rw [eq]; simp [valueAt]
          rw [tsum_eq_single k, indicator_of_mem (show ω ∈ pathEvent X 0 r x k from ⟨b,hb,ev⟩),
            indicator_of_mem (show ω ∈ {ω | ∃ b, X.HasScore 0 r 0 x 0 ω b} from ⟨b,hb⟩)]
          · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            exact mul_le_mul_of_nonneg_left (ev ▸ hb.le_score hω.1 hω.2) hθ
          · intro j hj
            refine indicator_of_notMem ?_ _
            rintro ⟨c,hc,ec⟩
            exact hj (value_inj X r (by rw [← ec, ← ev, hc.unique hb]))
        · refine le_trans (le_of_eq ?_) zero_le
          refine tsum_eq_zero_iff.mpr fun k => indicator_of_notMem ?_ _
          rintro ⟨b,hb,-⟩
          exact h ⟨b,hb⟩

/-- The width of the starts that count. -/
def joinWidth (Θ : ℝ) : ℝ := pathRate 2 + pathRate (4 * (1 + Θ)) + 4 + 2 * Θ

lemma rate_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ pathRate L := by unfold pathRate; positivity

/-- A far start has little weight. -/
lemma start_far {Θ θ r : ℝ} (hθ : 0 ≤ θ) (hΘ : θ ≤ Θ) (hr : 1 ≤ r) {x : ℤ}
    (hx : joinWidth Θ * r ≤ |(x:ℝ)|) :
    startWeight X θ r x ≤ ENNReal.ofReal (5 * Real.exp (-(|(x:ℝ)| - joinWidth Θ * r))) := by
  have r0 : 0 ≤ r := by linarith
  have T0 : 0 ≤ Θ := hθ.trans hΘ
  let G := X.score 0 r 0 0
  let E : Set S := {ω | ∃ b, X.HasScore 0 r 0 x 0 ω b}
  have R2 := rate_nonneg (by norm_num : (0:ℝ) ≤ 2)
  have R4 := rate_nonneg (by positivity : 0 ≤ 4 * (1 + Θ))
  obtain ⟨gi,gb⟩ := score_moments X r0 (by linarith : 1 ≤ 2 * (1 + Θ))
  rw [show 2 * (2 * (1 + Θ)) = 4 * (1 + Θ) by ring] at gb
  have pE : X.law.real E ≤ 3 * Real.exp (pathRate 2 * r - 2 * (|(x:ℝ)| - 1)) := by
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
      (reach_rate X (z := |(x:ℝ)| - 1) r0 (by norm_num : (0:ℝ) ≤ 2))
    rintro ω ⟨b,hb⟩
    exact ⟨x,b,hb,Or.inl (by linarith)⟩
  have sq (ω : S) : Real.exp (θ * G ω)^2 ≤ Real.exp (2 * (1 + Θ) * |G ω|) := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have a := mul_le_mul_of_nonneg_left (le_abs_self (G ω)) hθ
    have b := mul_le_mul_of_nonneg_right hΘ (abs_nonneg (G ω))
    push_cast
    linarith [abs_nonneg (G ω)]
  let t := |(x:ℝ)| - joinWidth Θ * r
  have t0 : 0 ≤ t := sub_nonneg.mpr hx
  let A := pathRate (4 * (1 + Θ)) * r + 2 * (1 + Θ) + t
  have fi := score_exp X r0 θ
  have h := small_part fi.aestronglyMeasurable (fun ω => (Real.exp_pos _).le) gi sq (E := E)
    (Real.exp_pos (-A))
  have one : Real.exp (-A) * ∫ ω, Real.exp (2 * (1 + Θ) * |G ω|) ∂X.law ≤ 7 * Real.exp (-t) := by
    refine (mul_le_mul_of_nonneg_left gb (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; simp only [A]; ring
  have two : X.law.real E / Real.exp (-A) ≤ 3 * Real.exp (-t) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    refine (mul_le_mul_of_nonneg_right pE (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have w : pathRate 2 * r + pathRate (4 * (1 + Θ)) * r + 4 + 2 * Θ ≤ joinWidth Θ * r := by
      unfold joinWidth
      nlinarith [mul_le_mul_of_nonneg_left hr T0]
    have w0 : 0 ≤ joinWidth Θ * r := le_trans (by positivity) w
    simp only [A, t]
    linarith
  refine (start_le X hθ r0 x).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal fi.integrableOn
    (.of_forall fun _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  change _ ≤ 5 * Real.exp (-t)
  linarith

/-- The constant of (E:mix-n-f07-1). -/
def joinConst (Θ : ℝ) : ℝ := 2 * joinWidth Θ + 22

lemma one_le_joinConst {Θ : ℝ} (hΘ : 0 ≤ Θ) : 1 ≤ joinConst Θ := by
  have := rate_nonneg (by norm_num : (0:ℝ) ≤ 2)
  have := rate_nonneg (by positivity : 0 ≤ 4 * (1 + Θ))
  unfold joinConst joinWidth; linarith

/-- **All starts together weigh at most C m Z_m(θ).** -/
theorem starts_le {Θ θ : ℝ} (hθ : 0 ≤ θ) (hΘ : θ ≤ Θ) {m : ℕ} (hm : 1 ≤ m) :
    ∑' x, startWeight X θ m x ≤
      ENNReal.ofReal (joinConst Θ * m * ∫ ω, Real.exp (θ * X.score 0 m 0 0 ω) ∂X.law) := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have T0 : 0 ≤ Θ := hθ.trans hΘ
  have W0 : 0 ≤ joinWidth Θ := by
    have := rate_nonneg (by norm_num : (0:ℝ) ≤ 2)
    have := rate_nonneg (by positivity : 0 ≤ 4 * (1 + Θ))
    unfold joinWidth; positivity
  let Z := ∫ ω, Real.exp (θ * X.score 0 m 0 0 ω) ∂X.law
  have Z1 : 1 ≤ Z := tilt_one X hθ
  let J := ⌈joinWidth Θ * m⌉₊
  have J1 : joinWidth Θ * m ≤ J := Nat.le_ceil _
  have J2 : (J:ℝ) ≤ joinWidth Θ * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have cast (x : ℤ) : (x.natAbs : ℝ) = |(x:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine (int_sum (J := J) (z := ENNReal.ofReal Z) (fun x => ?_) fun x hx => ?_).trans ?_
  · refine (start_le X hθ m.cast_nonneg x).trans ((setLIntegral_le_lintegral _ _).trans_eq ?_)
    exact expMean_eq X m.cast_nonneg
  · have h : (J:ℝ) ≤ |(x:ℝ)| := by rw [← cast]; exact_mod_cast hx
    refine (start_far X hθ hΘ m1 (J1.trans h)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [cast]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul J.cast_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : 2 * (J:ℝ) + 20 ≤ joinConst Θ * m := by unfold joinConst; nlinarith
    have b := mul_le_mul_of_nonneg_right a (by linarith : 0 ≤ Z)
    change 2 * ((J:ℝ) * Z + 10) ≤ joinConst Θ * m * Z
    linarith

/-- i blocks of length m cost at most (C m Z_m(θ))^i. -/
theorem blocks_le {Θ θ : ℝ} (hθ : 0 ≤ θ) (hΘ : θ ≤ Θ) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    ∫ ω, Real.exp (θ * X.score 0 ((i+1 : ℕ) * m) 0 0 ω) ∂X.law ≤
      (joinConst Θ * m * tiltMean X θ m)^(i+1) := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) ≤ m := by linarith
  have T0 : 0 ≤ Θ := hθ.trans hΘ
  have C1 : 1 ≤ joinConst Θ := one_le_joinConst T0
  have Z1 : 1 ≤ tiltMean X θ m := tilt_one X hθ
  let W := joinConst Θ * m * tiltMean X θ m
  have W0 : 0 ≤ W := by positivity
  have main : expMean X θ ((i+1 : ℕ) * m) ≤ ENNReal.ofReal (W^(i+1)) := by
    induction i with
    | zero =>
      rw [zero_add, Nat.cast_one, one_mul, pow_one, expMean_eq X m0]
      refine ENNReal.ofReal_le_ofReal ?_
      exact le_mul_of_one_le_left (integral_nonneg fun _ => (Real.exp_pos _).le)
        (one_le_mul_of_one_le_of_one_le C1 m1)
    | succ i ih =>
      have e : ((i+1+1 : ℕ) : ℝ) * m = (i+1 : ℕ) * m + m := by push_cast; ring
      rw [e, pow_succ', ENNReal.ofReal_mul W0]
      exact (join_block X (by positivity) m0).trans (mul_le_mul' (starts_le X hθ hΘ hm) ih)
  rw [expMean_eq X (by positivity)] at main
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp main

/-- **(E:mix-n-f07-1).** The first clause of `UniformLowerScoresEvery`, for one diagram whose
costs converge to the rate. The constant C is chosen before the fraction. -/
theorem first_inequality {Θ θ y : ℝ} (hθ : 0 ≤ θ) (hΘ : θ ≤ Θ) {m : ℕ} (hm : 1 ≤ m)
    (pos : ∀ n : ℕ, 1 ≤ n → 0 < gainChance X y n)
    (lim : Tendsto (gainCost X y) atTop (𝓝 (stickyRate X y))) :
    Real.exp (m * (θ * (X.speed 0 + y) - stickyRate X y)) ≤
      joinConst Θ * m * tiltMean X θ m := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0:ℝ) < m := by linarith
  let W := joinConst Θ * m * tiltMean X θ m
  have step (i : ℕ) :
      Real.exp (m * (θ * (X.speed 0 + y) - gainCost X y ((i+1) * m))) ≤ W := by
    let n := (i+1) * m
    have n1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have n0 : (0:ℝ) < n := by exact_mod_cast n1
    have en : (n:ℝ) = (i+1 : ℕ) * m := by simp [n]
    have pn := pos n n1
    have chance : gainChance X y n = Real.exp (-(n * gainCost X y n)) := by
      rw [gainCost, mul_div_cancel₀ _ n0.ne', neg_neg, Real.exp_log pn]
    have markov : Real.exp (θ * ((X.speed 0 + y) * n)) * gainChance X y n ≤ W^(i+1) := by
      refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (μ := X.law)
        (f := fun ω => Real.exp (θ * X.score 0 n 0 0 ω))
        (.of_forall fun _ => (Real.exp_pos _).le) (score_exp X n0.le θ)
        (Real.exp (θ * ((X.speed 0 + y) * n)))).trans ?_)
      · refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _))
          (Real.exp_pos _).le
        exact fun ω h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ)
      · rw [en]
        exact blocks_le X hθ hΘ hm i
    have W0 : 0 ≤ W := by
      have h := blocks_le X hθ hΘ hm 0
      rw [zero_add, pow_one] at h
      exact (integral_nonneg fun _ => (Real.exp_pos _).le).trans h
    refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le W0 i.succ_ne_zero).mp (le_trans ?_ markov)
    rw [chance, ← Real.exp_add, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    change ((i+1 : ℕ) : ℝ) * (m * (θ * (X.speed 0 + y) - gainCost X y n)) = _
    rw [en]; ring
  have sub : Tendsto (fun i : ℕ => (i+1) * m) atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (Nat.le_mul_of_pos_right _ hm)) tendsto_id
  refine le_of_tendsto (((Real.continuous_exp.tendsto _).comp
    (((lim.comp sub).const_sub _).const_mul (m:ℝ)))) (.of_forall step)

/-- The whole first clause of the list, from the rate. -/
theorem first_clause (rate : UniformStickyRate.{v}) (Θ : ℝ) :
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (m : ℕ) (θ : ℝ),
      1 ≤ m → 0 ≤ θ → θ ≤ Θ →
        Integrable (fun ω => Real.exp (θ * X.score 0 m 0 0 ω)) X.law ∧
        ∀ y : ℝ, 0 < y → Real.exp (m * (θ * (X.speed 0 + y) - stickyRate X y)) ≤
          joinConst Θ * m * tiltMean X θ m := by
  obtain ⟨_,_,_,_,-,-,-,-,-,-,h⟩ := rate
  intro S _ X m θ hm hθ hΘ
  refine ⟨score_exp X m.cast_nonneg θ,fun y hy => ?_⟩
  exact first_inequality X hθ hΘ hm ((h S X).1 y hy).1 ((h S X).1 y hy).2

end TetrominoDeposition.Mix
