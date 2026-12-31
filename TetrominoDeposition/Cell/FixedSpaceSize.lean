/-
Le Chen. The size of a flat height difference at fixed fraction: for t ≥ t₀ every norm of X_d
= H_t(0) - H_t(d) is of order min(√d, B(t)), with B the inverse scale of the speed. Used for
T:fixed-space (real orders), and stated for T:fixed-scale. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.Edge.Proof
public import TetrominoDeposition.Cell.FixedSpaceAnalysis
public import TetrominoDeposition.Cell.FixedVarianceLower
public import TetrominoDeposition.Cell.FlatScore
public import TetrominoDeposition.Cell.PowerUsesClosure
public import TetrominoDeposition.Endgame.Table.Scale
public import TetrominoDeposition.Mix.StretchedMoments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.FixedSpaceProof

open Graphical Endgame Competition FlatIncrements FixedVariance

universe u

/-- The closed inputs at one fraction, at one common velocity and one scale. -/
lemma space_inputs (α : unitInterval) (hα : 0 < (α:ℝ)) :
    FlatSpatialMoments.{u} α ∧ IncrementWeights.{u} α ∧ ∃ v B : ℝ → ℝ,
      CommonVelocityOn.{u} α v ∧ PhysicalScaleProps v B ∧ FixedTailBounds.{u} α v B ∧
        TwoProfileBounds.{u} α B := by
  obtain ⟨fm,iw,ip⟩ := moments_weights.{u} α hα (savingBand Edge.edgeChord α hα)
  obtain ⟨v,B,-,-,-,cv,sp,-,-,-,-,-,ft,tp,-⟩ :=
    common_scale.{u} α hα fm ip (zeroSlopeSaving Edge.edgeChord α hα)
  exact ⟨fm,iw,v,B,cv,sp,ft,tp⟩

/-- Moments of the centred height at one site, at the scale B. -/
lemma site_power {α : unitInterval} {v B : ℝ → ℝ} (hB : ∀ t, 0 < t → 0 < B t)
    (ft : FixedTailBounds.{u} α v B) :
    ∃ (L : ℕ → ℝ) (t₀ : ℝ), ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      ∀ t : Time, t₀ ≤ (t:ℝ) → 0 < t → ∀ (y : ℤ) (n : ℕ), 1 ≤ n →
        Integrable (fun ω => |S N M t y ω - t * v 0| ^ n) P ∧
          ∫ ω, |S N M t y ω - t * v 0| ^ n ∂P ≤ L n * B t ^ n := by
  obtain ⟨-,t₀,C,c,hC,hc,h⟩ := ft
  refine ⟨fun n => Mix.stretchedMoment (max C (Real.exp (c * 1 ^ (1:ℝ)))) c 1 n, t₀, ?_⟩
  intro Ω _ P _ N M hm t ht ht0 y n hn
  have hb : 0 < B t := hB t (by exact_mod_cast ht0)
  let Z := fun ω => (S N M t y ω - t * v 0) / B t
  have hZ : AEMeasurable Z P :=
    ((site_integrable hm t y).aemeasurable.sub aemeasurable_const).div_const _
  have tail : ∀ r : ℝ, 0 < r → 1 ≤ r → P.real {ω | r < |Z ω|} ≤ C * Real.exp (-c * r ^ (1:ℝ)) := by
    intro r _ hr
    have h1 := (h Ω P N M hm).2.1 t ht t le_rfl y r hr
    rw [Real.rpow_one, neg_mul]
    refine le_trans ?_ h1
    refine le_trans ?_ (le_add_of_nonneg_right measureReal_nonneg)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [site_eq hm t y] with ω he hw
    change r < |(S N M t y ω - t * v 0) / B t| at hw
    rwa [abs_div, abs_of_pos hb, lt_div_iff₀ hb, ← he] at hw
  obtain ⟨i,b⟩ := Mix.stretched_moment_from hZ hc one_pos tail hn
  have e : ∀ ω, |S N M t y ω - t * v 0| ^ n = B t ^ n * |Z ω| ^ n := fun ω => by
    simp only [Z, abs_div, abs_of_pos hb, div_pow]
    field_simp
  simp only [e]
  refine ⟨i.const_mul _, ?_⟩
  rw [integral_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right b (by positivity)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma space_meas (hm : MarkedClocks α P N M) (t : Time) (n : ℕ) : AEMeasurable (diff N M t n) P :=
  (site_integrable hm t 0).aemeasurable.sub (site_integrable hm t n).aemeasurable

/-- All integer moments of a difference are finite, at every age. -/
lemma space_int (hm : MarkedClocks α P N M) {t : Time} (n k : ℕ) (hn : 1 ≤ n) :
    Integrable (fun ω => diff N M t n ω ^ k) P :=
  ((priceMoments.{u}).2 α Ω P N M hm t (n:ℤ) (by exact_mod_cast hn)).2.1 k

lemma space_abs_int (hm : MarkedClocks α P N M) {t : Time} (n k : ℕ) (hn : 1 ≤ n) :
    Integrable (fun ω => |diff N M t n ω| ^ k) P := by
  simpa only [abs_pow] using (space_int hm (t := t) n k hn).abs

/-- The second moment increases with the distance. -/
lemma second_mono (hm : MarkedClocks α P N M) (t : Time) {m n : ℕ} (h1 : 1 ≤ m) (h : m ≤ n) :
    ∫ ω, diff N M t m ω ^ 2 ∂P ≤ ∫ ω, diff N M t n ω ^ 2 ∂P := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine ih.trans ?_
    have PM := (priceMoments.{u}).2 α Ω P N M hm t (n:ℤ) (by exact_mod_cast h1.trans hn)
    have := PM.2.2.2.1.nonneg PM.2.2.1
    have e1 : flatMoment P N M t n 2 = ∫ ω, diff N M t n ω ^ 2 ∂P := rfl
    have e2 : flatMoment P N M t ((n:ℤ) + 1) 2 = ∫ ω, diff N M t (n+1) ω ^ 2 ∂P := by
      rw [← cast_succ_int]; rfl
    rw [e1, e2] at this
    linarith

omit [IsProbabilityMeasure P] in
/-- The mean modulus of a height difference is the same with the independent profile added. -/
lemma height_diff [IsProbabilityMeasure P] (hm : MarkedClocks α P N M) (t : Time) (m : ℕ)
    (σ : Measure (Profile ℝ)) [IsProbabilityMeasure σ] :
    let F := fun p : Ω × Profile ℝ => height (N p.1) (M p.1) t m 0 - height (N p.1) (M p.1) t 0 0
    Integrable F (P.prod σ) ∧ ∫ p, |F p| ∂P.prod σ = ∫ ω, |diff N M t m ω| ∂P := by
  let f := fun ω => height (N ω) (M ω) t m 0 - height (N ω) (M ω) t 0 0
  have he : f =ᵐ[P] fun ω => - diff N M t m ω := by
    filter_upwards [site_eq hm t m, site_eq hm t 0] with ω h1 h2
    simp only [f, h1, h2, diff, field]
    ring
  have hi : Integrable (fun ω => - diff N M t m ω) P :=
    ((site_integrable hm t 0).sub (site_integrable hm t m)).neg
  refine ⟨(hi.congr he.symm).comp_fst σ, ?_⟩
  let g := fun ω => |f ω|
  change (∫ p : Ω × Profile ℝ, g p.1 ∂P.prod σ) = _
  rw [integral_fun_fst, probReal_univ, one_smul]
  refine integral_congr_ae (he.mono fun ω h => ?_)
  simp only [g, h, abs_neg]

/-- Below the scale B the flat height is as rough as the stationary profile. -/
lemma flat_rough {α : unitInterval} {B : ℝ → ℝ} (tp : TwoProfileBounds.{u} α B) :
    ∃ c k t₀ : ℝ, 0 < c ∧ 0 < k ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      ∀ t : Time, t₀ ≤ (t:ℝ) → 0 < B t → ∀ m : ℕ, 1 ≤ m → √m ≤ k * B t →
        c * √m ≤ ∫ ω, |diff N M t m ω| ∂P := by
  obtain ⟨σ,hσ,c,C,t₀,hc,hC,hh⟩ := tp
  refine ⟨c/2,c/(2*C),t₀,by positivity,by positivity,?_⟩
  intro Ω _ P _ N M hm t ht hb m h1 hk
  obtain ⟨hg,hz⟩ := hh Ω P N M hm t ht
  let G := fun (i : ℤ) (p : Ω × Profile ℝ) => height (N p.1) (M p.1) t i p.2
  let H := fun (i : ℤ) (p : Ω × Profile ℝ) => height (N p.1) (M p.1) t i 0
  obtain ⟨iY,bY⟩ := telescope G H (C / B t) hz m
  obtain ⟨iF,bF⟩ := height_diff hm t m σ
  obtain ⟨iG,bG⟩ := hg m h1
  have h2 : ∫ p, |G m p - G 0 p| ∂P.prod σ ≤
      ∫ p, (|(G m p - G 0 p) - (H m p - H 0 p)| + |H m p - H 0 p|) ∂P.prod σ :=
    integral_mono iG.abs (iY.abs.add iF.abs) fun p => by
      simpa only [sub_add_cancel] using
        abs_add_le ((G m p - G 0 p) - (H m p - H 0 p)) (H m p - H 0 p)
  rw [integral_add iY.abs iF.abs, bF] at h2
  have h3 : (m:ℝ) * (C / B t) ≤ c / 2 * √m := by
    have h4 : (m:ℝ) = √m * √m := (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
    have h5 := mul_le_mul_of_nonneg_right hk (show 0 ≤ C / B t by positivity)
    have h6 : c / (2*C) * B t * (C / B t) = c / 2 := by field_simp
    rw [h6] at h5
    calc (m:ℝ) * (C / B t) = √m * (√m * (C / B t)) := by rw [← mul_assoc, ← h4]
      _ ≤ √m * (c / 2) := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)
      _ = _ := mul_comm _ _
  have h7 : c * √m ≤ ∫ p, |G m p - G 0 p| ∂P.prod σ := bG
  linarith

/-- For late times, the integer moments of X_d from above and its second moment from below, at the
scale min(√d, B(t)). All constants come before the space. -/
theorem space_late (α : unitInterval) (hα : 0 < (α:ℝ)) :
    ∃ v B : ℝ → ℝ, CommonVelocityOn.{u} α v ∧ PhysicalScaleProps v B ∧
      FixedTailBounds.{u} α v B ∧ TwoProfileBounds.{u} α B ∧
      ∃ (D : ℕ → ℝ) (c t₀ : ℝ), (∀ n, 1 ≤ D n) ∧ 0 < c ∧ 1 ≤ t₀ ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
          ∀ t : Time, t₀ ≤ (t:ℝ) → ∀ d : ℕ, 1 ≤ d →
            let s := min √d (B t)
            1 ≤ s ∧ (∀ n : ℕ, 4 ≤ n → ∫ ω, |diff N M t d ω| ^ n ∂P ≤ D n * s ^ n) ∧
              c * s ^ 2 ≤ ∫ ω, diff N M t d ω ^ 2 ∂P := by
  obtain ⟨⟨K,fm⟩,-,v,B,cv,sp,ft,tp⟩ := space_inputs.{u} α hα
  obtain ⟨L,t₁,site⟩ := site_power sp.1 ft
  obtain ⟨c,k,t₂,hc,hk,rough⟩ := flat_rough tp
  obtain ⟨t₃,h₃⟩ := eventually_atTop.mp ((sp.2.2.2.1.eventually_ge_atTop 1).and
    ((sp.2.2.2.1.const_mul_atTop hk).eventually_ge_atTop 1))
  refine ⟨v,B,cv,sp,ft,tp,fun n => max 1 (max (K n) (2^(n-1) * (L n + L n))),
    min (c^2) (c^2 * k^2 / 2),max 1 (max t₁ (max t₂ t₃)),fun n => le_max_left _ _,
    by positivity,le_max_left _ _,?_⟩
  intro Ω _ P _ N M hm t ht d hd s
  obtain ⟨ht0,ht'⟩ := max_le_iff.1 ht
  obtain ⟨ht1,ht'⟩ := max_le_iff.1 ht'
  obtain ⟨ht2,ht3⟩ := max_le_iff.1 ht'
  obtain ⟨hB,hkB⟩ := h₃ t ht3
  have hd1 : 1 ≤ √(d:ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have hs : 1 ≤ s := le_min hd1 hB
  have hB0 : 0 < B t := by linarith
  refine ⟨hs,fun n hn => ?_,?_⟩
  · -- from above
    have a1 : ∫ ω, |diff N M t d ω| ^ n ∂P ≤ K n * √d ^ n := by
      have h := (fm Ω P N M hm t ht0 n hn 0 d hd).2.2
      simp only [Real.rpow_natCast, zero_add] at h
      refine (integral_congr_ae (.of_forall fun ω => ?_)).trans_le h
      simp only [diff, field]
      rw [abs_sub_comm]
    have a2 : ∫ ω, |diff N M t d ω| ^ n ∂P ≤ 2^(n-1) * (L n + L n) * B t ^ n := by
      have ht4 : 0 < t := by exact_mod_cast (zero_lt_one.trans_le ht0)
      obtain ⟨i0,b0⟩ := site Ω P N M hm t ht1 ht4 0 n (by omega)
      obtain ⟨i1,b1⟩ := site Ω P N M hm t ht1 ht4 d n (by omega)
      refine (integral_mono (space_abs_int hm d n hd) ((i0.add i1).const_mul (2^(n-1)))
        fun ω => ?_).trans ?_
      · have h1 : |diff N M t d ω| ≤ |S N M t 0 ω - t * v 0| + |S N M t d ω - t * v 0| := by
          have := abs_sub (S N M t 0 ω - t * v 0) (S N M t d ω - t * v 0)
          rwa [sub_sub_sub_cancel_right] at this
        exact (pow_le_pow_left₀ (abs_nonneg _) h1 n).trans
          (add_pow_le (abs_nonneg _) (abs_nonneg _) n)
      · simp only [Pi.add_apply]
        rw [integral_const_mul, integral_add i0 i1, mul_assoc, add_mul]
        gcongr
    rcases le_total √(d:ℝ) (B t) with h | h
    · rw [show s = √d from min_eq_left h]
      exact a1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
    · rw [show s = B t from min_eq_right h]
      exact a2.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  · -- from below
    have low : ∀ m : ℕ, 1 ≤ m → √m ≤ k * B t → c^2 * m ≤ ∫ ω, diff N M t m ω ^ 2 ∂P := by
      intro m h1 h2
      have h3 := rough Ω P N M hm t ht2 hB0 m h1 h2
      have i1 : Integrable (fun ω => |diff N M t m ω|) P := by
        simpa only [pow_one] using space_abs_int hm (t := t) m 1 h1
      have h4 := first_sq i1 (space_int hm m 2 h1)
      have h5 := pow_le_pow_left₀ (by positivity) h3 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at h5
      exact h5.trans h4
    rcases le_total √(d:ℝ) (k * B t) with h | h
    · refine le_trans ?_ (low d hd h)
      have h1 : s ^ 2 ≤ d := by
        have := pow_le_pow_left₀ (by linarith) (min_le_left √(d:ℝ) (B t)) 2
        rwa [Real.sq_sqrt (Nat.cast_nonneg d)] at this
      exact mul_le_mul (min_le_left _ _) h1 (by positivity) (by positivity)
    · set x := (k * B t)^2 with hx
      have hx1 : 1 ≤ x := one_le_pow₀ hkB
      have hm1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx1
      have hm2 : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le (by positivity)
      have hm3 : x / 2 ≤ ⌊x⌋₊ := by
        have h1 := Nat.lt_floor_add_one x
        have h2 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hm1
        linarith
      have hxd : x ≤ d := by
        have := pow_le_pow_left₀ (by positivity) h 2
        rwa [Real.sq_sqrt (Nat.cast_nonneg d)] at this
      have hmd : ⌊x⌋₊ ≤ d := by exact_mod_cast hm2.trans hxd
      refine le_trans ?_ ((low _ hm1 ((Real.sqrt_le_sqrt hm2).trans_eq
        (Real.sqrt_sq (by positivity)))).trans (second_mono hm t hm1 hmd))
      have h1 : s ^ 2 ≤ B t ^ 2 := pow_le_pow_left₀ (by linarith) (min_le_right _ _) 2
      calc min (c^2) (c^2 * k^2 / 2) * s ^ 2 ≤ c^2 * k^2 / 2 * B t ^ 2 :=
            mul_le_mul (min_le_right _ _) h1 (by positivity) (by positivity)
        _ = c^2 * (x / 2) := by rw [hx]; ring
        _ ≤ _ := by gcongr

end TetrominoDeposition.Cell.FixedSpaceProof

namespace TetrominoDeposition.Cell

open Graphical Endgame FlatIncrements FixedSpaceProof

universe u

/-- **The size of a flat height difference**, at fixed 0 < α ≤ 1: there is one t₀ such that for
t ≥ t₀, d ≥ 1 and every real q ≥ 1 the norm of X_d = H_t(0) - H_t(d) in L^q lies between two
multiples of min(√d, B(t)). Here B is the inverse scale of the common speed v, and the constants
depend on α and q. The tails and the two profiles at B are the hypotheses of `fixedVariance`, which
compares B² with the variance. All moments are finite, so the integrals have their meaning. -/
theorem flatSize (α : unitInterval) (hα : 0 < (α:ℝ)) :
    ∃ v B : ℝ → ℝ, CommonVelocityOn.{u} α v ∧ PhysicalScaleProps v B ∧
      FixedTailBounds.{u} α v B ∧ TwoProfileBounds.{u} α B ∧
      ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ q : ℝ, 1 ≤ q → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
          (N : S → Counts) (M : S → Bits), MarkedClocks α P N M →
          ∀ H : S → ℤ → ℝ≥0 → ℕ, FlatSolution P N M H →
            ∀ t : ℝ≥0, t₀ ≤ (t:ℝ) → ∀ d : ℕ, 1 ≤ d →
              let X := fun ω => (H ω 0 t : ℝ) - (H ω d t : ℝ)
              let A := (∫ ω, |X ω| ^ q ∂P) ^ (1 / q)
              Integrable (fun ω => |X ω| ^ q) P ∧
                c * min √d (B t) ≤ A ∧ A ≤ C * min √d (B t) := by
  obtain ⟨v,B,cv,sp,ft,tp,D,c,t₀,hD,hc,ht₀,h⟩ := space_late.{u} α hα
  refine ⟨v,B,cv,sp,ft,tp,t₀,ht₀,fun q hq => ?_⟩
  have hD4 := zero_lt_one.trans_le (hD 4)
  set n := max 4 ⌈q⌉₊
  have hDn := zero_lt_one.trans_le (hD n)
  have hq0 : 0 < q := by linarith
  refine ⟨c / (2 * √(2 * D 4 / c)),(1 + D n) ^ (1/q),by positivity,by positivity,?_⟩
  intro S _ P _ N M hm H hH t ht d hd X A
  obtain ⟨hs,up,low⟩ := h S P N M hm t ht d hd
  set s := min √(d:ℝ) (B t)
  have hs0 : 0 < s := by linarith
  have hX : X =ᵐ[P] diff N M t d := (flat_score hm hH).mono fun ω hw => by
    simp only [X, hw 0 t, hw d t]; rfl
  have hqn : q ≤ n := (Nat.le_ceil q).trans (by exact_mod_cast le_max_right _ _)
  obtain ⟨iq,bq⟩ := moment_real (space_meas hm t d) hs0 (space_abs_int hm d n hd)
    (up n (le_max_left _ _)) hq0.le hqn
  have hXq : (fun ω => |X ω| ^ q) =ᵐ[P] fun ω => |diff N M t d ω| ^ q :=
    hX.mono fun ω hw => by simp only [hw]
  have eA : A = (∫ ω, |diff N M t d ω| ^ q ∂P) ^ (1/q) := by
    simp only [A, integral_congr_ae hXq]
  refine ⟨iq.congr hXq.symm,?_,?_⟩
  · have i1 : Integrable (fun ω => |diff N M t d ω|) P := by
      simpa only [pow_one] using space_abs_int hm (t := t) d 1 hd
    refine (first_lower hs0 hc hD4 i1 (space_int hm d 2 hd) (space_abs_int hm d 4 hd) low
      (up 4 le_rfl)).trans ?_
    have hj := ConvexOn.map_integral_le (μ := P) (convexOn_rpow hq)
      (f := fun ω => |diff N M t d ω|) (Real.continuous_rpow_const hq0.le).continuousOn
      isClosed_Ici (.of_forall fun ω => abs_nonneg _) i1 iq
    have h0 : 0 ≤ ∫ ω, |diff N M t d ω| ∂P := integral_nonneg fun ω => abs_nonneg _
    rw [eA]
    have h1 := Real.rpow_le_rpow (by positivity) hj (by positivity : 0 ≤ 1/q)
    rwa [← Real.rpow_mul h0, mul_one_div_cancel hq0.ne', Real.rpow_one] at h1
  · rw [eA]
    have h0 : 0 ≤ ∫ ω, |diff N M t d ω| ^ q ∂P := integral_nonneg fun ω => by positivity
    refine (Real.rpow_le_rpow h0 bq (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hs0.le,
      mul_one_div_cancel hq0.ne', Real.rpow_one]

end TetrominoDeposition.Cell
