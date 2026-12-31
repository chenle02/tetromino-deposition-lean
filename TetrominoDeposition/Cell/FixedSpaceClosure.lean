/-
Le Chen. T:fixed-space, the proof: spatial moments of the flat height at every time t > 0,
with real orders. Early times use the depth of the search and the even powers of the vacancy
identity; late times use the integer estimates at the scale min(√d, B(t)) of `flatSize`.
-/
module

public import TetrominoDeposition.Cell.FixedSpaceSize
public import TetrominoDeposition.Cell.FixedSpaceTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.FixedSpaceProof

open Graphical Endgame Competition FlatIncrements FixedVariance

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The increase of the excess at the price a, from the distance d to d + 1. -/
def price_step (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (t : Time) (d : ℕ) (a : ℤ) : ℝ :=
  excess P N M t (d+1) a - excess P N M t d a

/-- The vacancy identity for even powers, in terms of the increases. -/
lemma step_excess (hm : MarkedClocks α P N M) (t : Time) {d : ℕ} (hd : 1 ≤ d) :
    (∀ a, 0 ≤ price_step P N M t d a) ∧
      HasSum (price_step P N M t d)
        ((∫ ω, diff N M t (d+1) ω ^ 2 ∂P - ∫ ω, diff N M t d ω ^ 2 ∂P) / 2) ∧
      ∀ m : ℕ, Even m → 2 ≤ m → HasSum (fun a => curvature m a * price_step P N M t d a)
        (∫ ω, diff N M t (d+1) ω ^ m ∂P - ∫ ω, diff N M t d ω ^ m ∂P) := by
  have PM := (priceMoments.{u}).2 α Ω P N M hm t (d:ℤ) (by exact_mod_cast hd)
  have e : ∀ k, flatMoment P N M t ((d:ℤ) + 1) k = ∫ ω, diff N M t (d+1) ω ^ k ∂P := fun k => by
    rw [← cast_succ_int]; rfl
  have e' : ∀ k, flatMoment P N M t d k = ∫ ω, diff N M t d ω ^ k ∂P := fun _ => rfl
  have er : tieCost P N M t d = price_step P N M t d := by
    funext a
    rw [price_step, excess_eq, excess_eq, cast_succ_int]; rfl
  obtain ⟨-,-,h1,h2,h3⟩ := PM
  simp only [e, e', er] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

/-- Moments bounded over a time interval, uniformly in the distance and the fraction. -/
lemma early_moment (T : ℝ) (hm : MarkedClocks α P N M) {t : Time} (ht : (t:ℝ) ≤ T) {d : ℕ}
    (hd : 1 ≤ d) (n : ℕ) :
    ∫ ω, |diff N M t d ω| ^ n ∂P ≤ 4 ^ n * n.factorial * Real.exp (Real.exp 2 * (24 * T)) := by
  let R := fun (j : ℤ) ω => (scoreDepth (N ω) j (initialWindow t) .output : ℝ)
  have hR : ∀ j, Integrable (fun ω => Real.exp (2 * R j ω)) P ∧
      ∫ ω, Real.exp (2 * R j ω) ∂P ≤ Real.exp (Real.exp 2 * (24 * T)) := fun j => by
    have h := (full_depth hm.1 j (initialWindow t) .output).2.2.2.2 2
    refine ⟨h.1,h.2.trans (Real.exp_le_exp.2 ?_)⟩
    have hw : ((initialWindow t).val.2 : ℝ) - (initialWindow t).val.1 = t := by
      simp [initialWindow]
    rw [hw]
    gcongr
  have hb : ∀ᵐ ω ∂P, |diff N M t d ω| ^ n ≤
      4 ^ n * n.factorial * ((Real.exp (2 * R 0 ω) + Real.exp (2 * R d ω)) / 2) := by
    filter_upwards [search_event hm.1] with ω hω
    have low (k : ℤ) := lineScore_nonneg (b := marks (M ω)) (z := k) (w := initialWindow t)
      (side := .output) (u := 0) hω.1 hω.2
    have up (k : ℤ) := score_bound (b := marks (M ω)) (z := k) (w := initialWindow t)
      (side := .output) (u := 0) hω.1 hω.2
    simp only [abs_zero, add_zero, mul_one] at up
    have r0 : 0 ≤ R 0 ω := Nat.cast_nonneg _
    have r1 : 0 ≤ R d ω := Nat.cast_nonneg _
    have h1 : |diff N M t d ω| ≤ 4 * (R 0 ω + R d ω) := by
      change |lineScore (N ω) (marks (M ω)) 0 (initialWindow t) .output 0 -
        lineScore (N ω) (marks (M ω)) d (initialWindow t) .output 0| ≤ _
      have u0 : _ ≤ 4 * R 0 ω := up 0
      have u1 : _ ≤ 4 * R d ω := up d
      exact abs_sub_le_iff.2 ⟨by linarith [low d],by linarith [low 0]⟩
    have h2 : (R 0 ω + R d ω) ^ n ≤ n.factorial * Real.exp (R 0 ω + R d ω) := by
      have := Real.pow_div_factorial_le_exp (R 0 ω + R d ω) (by positivity) n
      rwa [div_le_iff₀' (by positivity)] at this
    have h3 : Real.exp (R 0 ω + R d ω) ≤ (Real.exp (2 * R 0 ω) + Real.exp (2 * R d ω)) / 2 := by
      rw [Real.exp_add, two_mul, two_mul, Real.exp_add, Real.exp_add]
      nlinarith [sq_nonneg (Real.exp (R 0 ω) - Real.exp (R d ω))]
    calc _ ≤ (4 * (R 0 ω + R d ω)) ^ n := pow_le_pow_left₀ (abs_nonneg _) h1 n
      _ = 4 ^ n * (R 0 ω + R d ω) ^ n := mul_pow _ _ _
      _ ≤ 4 ^ n * (n.factorial * Real.exp (R 0 ω + R d ω)) := by gcongr
      _ ≤ 4 ^ n * (n.factorial * ((Real.exp (2 * R 0 ω) + Real.exp (2 * R d ω)) / 2)) := by
          gcongr
      _ = _ := by ring
  refine (integral_mono_ae (space_abs_int hm (t := t) d n hd)
    ((((hR 0).1.add (hR d).1).div_const 2).const_mul _) hb).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_div, integral_add (hR 0).1 (hR d).1]
  have h0 := (hR 0).2
  have h1 := (hR d).2
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

lemma one_int (hm : MarkedClocks α P N M) (t : Time) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    Integrable (fun ω => (1 + |diff N M t d ω|) ^ n) P := by
  have hY := space_meas hm t d
  refine (((integrable_const (1:ℝ)).add
    (space_abs_int hm (t := t) d n hd)).const_mul (2^(n-1))).mono'
    (((continuous_const.add continuous_abs).pow n).measurable.comp_aemeasurable
      hY).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simpa only [one_pow, Pi.add_apply] using
    add_pow_le (zero_le_one (α := ℝ)) (abs_nonneg (diff N M t d ω)) n

/-- **One scale for each time and distance.** With 1 ≤ s ≤ √d the integer moments have order s^n,
the integer weights order s^n, and the second moment of 1 + |X_d| is at least c s². -/
theorem space_scale (α : unitInterval) (hα : 0 < (α:ℝ)) :
    ∃ (D W : ℕ → ℝ) (c : ℝ), 0 < c ∧ (∀ n, 0 ≤ D n) ∧ (∀ n, 0 ≤ W n) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        ∀ (t : Time) (d : ℕ), 1 ≤ d → ∃ s : ℝ, 1 ≤ s ∧ s ≤ √d ∧
          (∀ n : ℕ, 4 ≤ n → ∫ ω, |diff N M t d ω| ^ n ∂P ≤ D n * s ^ n) ∧
          c * s ^ 2 ≤ ∫ ω, (1 + |diff N M t d ω|) ^ 2 ∂P ∧
          ∀ n : ℕ, Summable (fun a : ℤ => (1 + |(a:ℝ)|) ^ n * price_step P N M t d a) ∧
            ∑' a : ℤ, (1 + |(a:ℝ)|) ^ n * price_step P N M t d a ≤ W n * s ^ n := by
  obtain ⟨-,⟨I,iw⟩,-⟩ := space_inputs.{u} α hα
  obtain ⟨-,B,-,-,-,-,D₁,c₁,t₀,hD₁,hc₁,ht₀,late⟩ := space_late.{u} α hα
  let E : ℕ → ℝ := fun n => 4 ^ n * n.factorial * Real.exp (Real.exp 2 * (24 * t₀))
  let G : ℕ → ℝ := fun k => 2 ^ (k-1) * (2 + D₁ (k+4))
  have hE : ∀ n, 0 ≤ E n := fun n => by positivity
  have hG : ∀ n, 1 ≤ G n := fun n => by
    have h1 : (1:ℝ) ≤ 2 ^ (n-1) := one_le_pow₀ one_le_two
    have h2 := hD₁ (n+4)
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  refine ⟨fun n => max (D₁ n) (E n),fun n => max (max (I n) 0 * G (n+2)) (2^n * E (2*n+2)),
    min c₁ 1,by positivity,fun n => le_max_of_le_right (hE n),
    fun n => le_max_of_le_right (by have := hE (2*n+2); positivity),?_⟩
  intro Ω _ P _ N M hm t d hd
  obtain ⟨r0,-,r2⟩ := step_excess hm t hd
  rcases le_total t₀ (t:ℝ) with ht | ht
  · obtain ⟨hs,up,low⟩ := late Ω P N M hm t ht d hd
    set s := min √(d:ℝ) (B t)
    have hs0 : 0 < s := by linarith
    refine ⟨s,hs,min_le_left _ _,fun n hn => (up n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),?_,fun n => ?_⟩
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (low.trans (integral_mono (space_int hm d 2 hd) (one_int hm t hd 2) fun ω => ?_))
      have := abs_nonneg (diff N M t d ω)
      dsimp only
      rw [← sq_abs]
      nlinarith
    · obtain ⟨-,h1,h2⟩ := iw Ω P N M hm t (ht₀.trans ht) d hd n
      refine ⟨h1,h2.trans ?_⟩
      -- the moment of order n + 2 at the scale s
      have g1 : ∫ ω, (1 + |diff N M t d ω|) ^ (n+2) ∂P ≤ G (n+2) * s ^ (n+2) := by
        obtain ⟨-,b⟩ := moment_real (q := ((n+2 : ℕ):ℝ)) (n := n+2+4) (space_meas hm t d) hs0
          (space_abs_int hm (t := t) d _ hd) (up _ (by omega)) (by positivity)
          (by exact_mod_cast Nat.le_add_right _ _)
        simp only [Real.rpow_natCast] at b
        refine (integral_mono (one_int hm t hd (n+2)) (((integrable_const (1:ℝ)).add
          (space_abs_int hm (t := t) d (n+2) hd)).const_mul (2^(n+2-1))) fun ω => ?_).trans ?_
        · simpa only [one_pow, Pi.add_apply] using
            add_pow_le (zero_le_one (α := ℝ)) (abs_nonneg (diff N M t d ω)) (n+2)
        · simp only [Pi.add_apply]
          rw [integral_const_mul, integral_add (integrable_const _)
            (space_abs_int hm (t := t) d _ hd)]
          simp only [integral_const, probReal_univ, one_smul, G]
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h3 : 1 ≤ s ^ (n+2) := one_le_pow₀ hs
          linarith
      have g2 : scale P N M t d n ≤ G (n+2) * s ^ n := by
        have hr : 0 ≤ (n:ℝ) / (n+2) := by positivity
        have hr1 : (n:ℝ) / (n+2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        have hG0 := zero_le_one.trans (hG (n+2))
        refine (Real.rpow_le_rpow (integral_nonneg fun ω => by positivity) g1 hr).trans ?_
        rw [Real.mul_rpow hG0 (by positivity), ← Real.rpow_natCast s (n+2),
          ← Real.rpow_mul hs0.le, show ((n+2 : ℕ):ℝ) * ((n:ℝ) / (n+2)) = n by
            push_cast; field_simp, Real.rpow_natCast]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (hG (n+2)) hr1
      have hS : 0 ≤ scale P N M t d n := Real.rpow_nonneg (integral_nonneg fun ω => by positivity) _
      calc I n * scale P N M t d n ≤ max (I n) 0 * (G (n+2) * s ^ n) :=
            mul_le_mul (le_max_left _ _) g2 hS (le_max_right _ _)
        _ = max (I n) 0 * G (n+2) * s ^ n := (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine ⟨1,le_rfl,Real.one_le_sqrt.2 (by exact_mod_cast hd),fun n _ => ?_,?_,fun n => ?_⟩
    · rw [one_pow, mul_one]
      exact (early_moment t₀ hm ht hd n).trans (le_max_right _ _)
    · rw [one_pow, mul_one]
      refine (min_le_right _ _).trans ?_
      calc (1:ℝ) = ∫ _ω, (1:ℝ) ∂P := by simp
        _ ≤ _ := integral_mono (integrable_const _) (one_int hm t hd 2) fun ω =>
          one_le_pow₀ (by linarith [abs_nonneg (diff N M t d ω)])
    · have h := r2 (2*n+2) ⟨n+1,by ring⟩ (by omega)
      have hb : ∀ a : ℤ, (1 + |(a:ℝ)|) ^ n * price_step P N M t d a ≤
          2^n * (curvature (2*n+2) a * price_step P N M t d a) := fun a => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (weight_curvature n a) (r0 a)
      have hS := h.summable.mul_left (2^n : ℝ)
      have h1 := hS.of_nonneg_of_le (fun a => mul_nonneg (by positivity) (r0 a)) hb
      refine ⟨h1,(h1.tsum_le_tsum hb hS).trans ?_⟩
      rw [tsum_mul_left, h.tsum_eq, one_pow, mul_one]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (le_max_right _ _)
      have ev : Even (2*n+2) := ⟨n+1,by ring⟩
      have b := early_moment t₀ hm ht (Nat.le_add_left 1 d) (2*n+2)
      simp only [ev.pow_abs] at b
      have b0 : 0 ≤ ∫ ω, diff N M t d ω ^ (2*n+2) ∂P := integral_nonneg fun ω => ev.pow_nonneg _
      linarith

end TetrominoDeposition.Cell.FixedSpaceProof

namespace TetrominoDeposition.Cell

open Graphical FlatIncrements FixedSpaceProof

universe u

/-- **T:fixed-space.** -/
theorem fixedSpace : FixedSpace.{u} := by
  intro α hα
  obtain ⟨D,W,c,hc,hD,hW,h⟩ := space_scale.{u} α hα
  refine ⟨fun p => (W 0 + W ⌈p⌉₊) / c ^ (p/2),fun q => (1 + D (max 4 ⌈q⌉₊)) ^ (1/q),W 0,?_⟩
  intro S _ P _ N M hm H hH t _ d hd X A U T
  obtain ⟨s,hs,hsd,up,low,wt⟩ := h S P N M hm t d hd
  have hs0 : 0 < s := by linarith
  have hX : ∀ m : ℕ, X m =ᵐ[P] diff N M t m := fun m => (flat_score hm hH).mono fun ω hw => by
    simp only [X, hw 0 t, hw m t]; rfl
  have eA : ∀ m, A m = (∫ ω, diff N M t m ω ^ 2 ∂P) / 2 := fun m =>
    congrArg (· / 2) (integral_congr_ae ((hX m).mono fun ω hw => by simp only [hw]))
  have eU : ∀ m a, U m a = excess P N M t m a := fun m a =>
    integral_congr_ae ((hX m).mono fun ω hw => by simp only [hw])
  have eT : ∀ p, T p = (∫ ω, (1 + |diff N M t d ω|) ^ (p+2) ∂P) ^ (p/(p+2)) := fun p =>
    congrArg (· ^ (p/(p+2))) (integral_congr_ae ((hX d).mono fun ω hw => by simp only [hw]))
  obtain ⟨r0,r1,-⟩ := step_excess hm t hd
  have w0 := wt 0
  simp only [pow_zero, one_mul, mul_one] at w0
  refine ⟨fun m q => ?_,fun p hp => ?_,⟨?_,?_⟩,fun q hq => ?_⟩
  · -- every moment is finite
    refine MemLp.ae_eq (hX m).symm ?_
    rcases Nat.eq_zero_or_pos m with rfl | h1
    · have : diff N M t 0 = fun _ => (0:ℝ) := by
        funext ω; simp [diff]
      rw [this]
      exact MemLp.zero'
    · have h2 : MemLp (diff N M t m) ((⌈q⌉₊ + 1 : ℕ) : ENNReal) P := by
        refine (integrable_norm_rpow_iff (space_meas hm t m).aestronglyMeasurable
          (by exact_mod_cast Nat.succ_ne_zero ⌈q⌉₊) (ENNReal.natCast_ne_top _)).1 ?_
        simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using
          space_abs_int hm (t := t) m (⌈q⌉₊ + 1) h1
      refine h2.mono_exponent ?_
      have h3 : q ≤ ((⌈q⌉₊ + 1 : ℕ) : ℝ≥0) := (Nat.le_ceil q).trans (by push_cast; simp)
      exact_mod_cast h3
  · -- the weights of real order p
    intro g
    have eg : g = fun a : ℤ => (1 + |(a:ℝ)|) ^ p * price_step P N M t d a := by
      funext a
      simp only [g, eU, price_step]
    obtain ⟨wn,wn'⟩ := wt ⌈p⌉₊
    obtain ⟨s1,s2⟩ := series_real r0 hs0 w0.1 w0.2 wn wn' hp (Nat.le_ceil p)
    rw [eg, eT]
    refine ⟨s1,s2.trans ?_⟩
    have hint : Integrable (fun ω => (1 + |diff N M t d ω|) ^ (p+2)) P := by
      set n := ⌈p+2⌉₊
      have i1 := one_int hm t hd n
      have hY : AEMeasurable (fun ω => 1 + |diff N M t d ω|) P :=
        (continuous_const.add continuous_abs).measurable.comp_aemeasurable (space_meas hm t d)
      have ea : ∀ ω, |(1 + |diff N M t d ω|)| = 1 + |diff N M t d ω| := fun ω =>
        abs_of_nonneg (by positivity)
      have := (moment_real (q := p+2) (n := n) (D := ∫ ω, (1 + |diff N M t d ω|) ^ n ∂P) hY
        one_pos (by simpa only [ea] using i1) (by simp only [ea, one_pow, mul_one]; exact le_rfl)
        (by linarith) (Nat.le_ceil _)).1
      simpa only [ea] using this
    have h3 := scale_lower (Y := diff N M t d) hs0 hc hp (one_int hm t hd 2) hint low
    have hcp : 0 < c ^ (p/2) := by positivity
    calc (W 0 + W ⌈p⌉₊) * s ^ p = (W 0 + W ⌈p⌉₊) / c ^ (p/2) * (c ^ (p/2) * s ^ p) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3
          (div_nonneg (add_nonneg (hW _) (hW _)) hcp.le)
  · rw [eA, eA]
    have := r1.nonneg r0
    linarith
  · rw [eA, eA]
    have := w0.2
    rw [r1.tsum_eq] at this
    linarith
  · -- the norms
    have hq0 : 0 < q := by linarith
    have hqn : q ≤ (max 4 ⌈q⌉₊ : ℕ) := (Nat.le_ceil q).trans (by exact_mod_cast le_max_right _ _)
    obtain ⟨-,b⟩ := moment_real (space_meas hm t d) hs0
      (space_abs_int hm (t := t) d (max 4 ⌈q⌉₊) hd) (up _ (le_max_left _ _)) hq0.le hqn
    have eq : ∫ ω, |X d ω| ^ q ∂P = ∫ ω, |diff N M t d ω| ^ q ∂P :=
      integral_congr_ae ((hX d).mono fun ω hw => by simp only [hw])
    rw [eq]
    refine (Real.rpow_le_rpow (integral_nonneg fun ω => by positivity) b (by positivity)).trans ?_
    have h1 := hD (max 4 ⌈q⌉₊)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hs0.le,
      mul_one_div_cancel hq0.ne', Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hsd (by positivity)

end TetrominoDeposition.Cell
