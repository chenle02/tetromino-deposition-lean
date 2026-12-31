/-
Le Chen. The edge chord, module 11 (half plane), part 4: E:power-edge-small (L:power-edge-two,
Book, Chapter 14): ‖f_r(0) − r v‖₂ = o(M_r), uniformly in the horizon T ≥ r.

The proof. Split E(f − r v)² = Var f + δ², δ = r v − E f. The mean part is small by module 8
(`mean_film`, with 0 ≤ δ from E:power-bias). If the variance were at least (ε/2) M²,
E:power-edge-mart would hold (module 10, `edge_mart` with c₀ = ε/2) and the paired chain from
x₀ = ⌈2 A r⌉ / r ≥ 2A, A = max(A₀, 3200 C₃, 1), would run N steps with the fair coin. By
`ch_tele` (module 11, part 3), Ê Φ(z_N) + Σ_{i<N} Ê gd(z_i) ≤ Φ(z₀) ≤ (2A + 1)², while Ê
Φ(z_N) ≥ −1 − (π/2) Ȳ with Ȳ the bound of E:power-edge-rewards (`edge_rewards`, with N δ / M ≤
1). Each Ê gd(z_i) is at least κ (`gd_lower`): Ê x_i = x₀ (`dgap`), stopped states have x ≤ A,
the mass above R is at most (L₁ + 1)/log R ≤ A/4 by Ê x log x ≤ L₁ (uniform integrability),
and |y| > R′ has mass at most Ȳ/R′ (Markov), all in one pointwise inequality (`pt_bound`). So
N κ ≤ (2A + 1)² + 1 + (π/2) Ȳ, false for N = ⌊…/κ⌋ + 1. The constants depend on ε only, not on
T. The transfer to Ω is as in `edge_mean`.
-/
module

public import TetrominoDeposition.Cell.Edge.HalfPlaneChain
public import TetrominoDeposition.Cell.Edge.Mean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

/-! ### Real inequalities -/

section Real

lemma xlogx_le_sq {x : ℝ} (hx : 0 ≤ x) : x * Real.log x ≤ x ^ 2 := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · have hl := Real.log_le_sub_one_of_pos h
    nlinarith

/-- The pointwise inequality behind the lower bound of the drift. With g₀ = A/(4(R² + R′²)): g₀
((x − A − (Φ + (π/2)|y| + 1)/log R)/R − |y|/R′) ≤ gd. -/
lemma pt_bound {x y Φv G A R R' : ℝ} (hx : 0 ≤ x) (hA : 0 < A) (hR : 1 < R) (hR' : 0 < R')
    (hΦ : x * Real.log x - Real.pi / 2 * |y| ≤ Φv) (hG : 0 ≤ G)
    (hGa : A < x → G = x / (4 * (x ^ 2 + y ^ 2))) :
    A / (4 * (R ^ 2 + R' ^ 2)) *
      ((x - A - (Φv + Real.pi / 2 * |y| + 1) / Real.log R) / R - |y| / R') ≤ G := by
  have hL : 0 < Real.log R := Real.log_pos hR
  have hR0 : 0 < R := by linarith
  have hg0 : 0 ≤ A / (4 * (R ^ 2 + R' ^ 2)) := by positivity
  have hxl := xlogx_ge hx
  have hT : 0 ≤ (Φv + Real.pi / 2 * |y| + 1) / Real.log R := by
    apply div_nonneg _ hL.le; linarith
  have hy0 : 0 ≤ |y| / R' := div_nonneg (abs_nonneg y) hR'.le
  rcases le_or_gt x A with hxA | hxA
  · -- stopped: the bracket is not positive
    have h1 : (x - A - (Φv + Real.pi / 2 * |y| + 1) / Real.log R) / R ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hR0.le
    have h2 : A / (4 * (R ^ 2 + R' ^ 2)) *
        ((x - A - (Φv + Real.pi / 2 * |y| + 1) / Real.log R) / R - |y| / R') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hg0 (by linarith)
    linarith
  rcases le_or_gt x R with hxR | hxR
  · rcases le_or_gt |y| R' with hyR | hyR
    · -- the good set
      have hb : (x - A - (Φv + Real.pi / 2 * |y| + 1) / Real.log R) / R - |y| / R' ≤ 1 := by
        have : (x - A - (Φv + Real.pi / 2 * |y| + 1) / Real.log R) / R ≤ 1 := by
          rw [div_le_one hR0]; linarith
        linarith
      have hgd : A / (4 * (R ^ 2 + R' ^ 2)) ≤ G := by
        rw [hGa hxA]
        have hx0 : 0 < x := hA.trans hxA
        have hy2 : y ^ 2 ≤ R' ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hyR 2
        have hx2 : x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hx hxR 2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : A * (4 * (x ^ 2 + y ^ 2)) ≤ x * (4 * (x ^ 2 + y ^ 2)) :=
          mul_le_mul_of_nonneg_right hxA.le (by positivity)
        have h2 : x * (4 * (x ^ 2 + y ^ 2)) ≤ x * (4 * (R ^ 2 + R' ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hx0.le
        linarith
      calc _ ≤ A / (4 * (R ^ 2 + R' ^ 2)) * 1 := mul_le_mul_of_nonneg_left hb hg0
        _ ≤ G := by rw [mul_one]; exact hgd
    · -- |y| above R'
      have h1 : (x - A - (Φv + Real.pi / 2 * |y| + 1) / Real.log R) / R ≤ 1 := by
        rw [div_le_one hR0]; linarith
      have h2 : 1 < |y| / R' := by rw [lt_div_iff₀ hR']; linarith
      have h3 : A / (4 * (R ^ 2 + R' ^ 2)) *
          ((x - A - (Φv + Real.pi / 2 * |y| + 1) / Real.log R) / R - |y| / R') ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hg0 (by linarith)
      linarith
  · -- x above R: the uniform integrability term absorbs x
    have hlx : Real.log R ≤ Real.log x := Real.log_le_log (by linarith) hxR.le
    have hx0 : 0 < x := by linarith
    have hT' : x ≤ (Φv + Real.pi / 2 * |y| + 1) / Real.log R := by
      rw [le_div_iff₀ hL]
      have : x * Real.log R ≤ x * Real.log x := mul_le_mul_of_nonneg_left hlx hx0.le
      linarith
    have h1 : (x - A - (Φv + Real.pi / 2 * |y| + 1) / Real.log R) / R ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hR0.le
    have h3 : A / (4 * (R ^ 2 + R' ^ 2)) *
        ((x - A - (Φv + Real.pi / 2 * |y| + 1) / Real.log R) / R - |y| / R') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hg0 (by linarith)
    linarith

lemma le_coinAvg (K : ℕ) {X : (ℕ → Bool) → ℝ} {b : ℝ} (h : ∀ c, b ≤ X c) : b ≤ coinAvg K X := by
  have := coinAvg_mono K (X := fun _ => b) (Y := X) h
  rwa [coinAvg_const] at this

lemma coinAvg_aff (K : ℕ) (a b d e : ℝ) (X Y : (ℕ → Bool) → ℝ) :
    coinAvg K (fun c => a - b * X c - d * Y c - e) =
      a - b * coinAvg K X - d * coinAvg K Y - e := by
  have h1 : coinAvg K (fun c => a - b * X c - d * Y c - e) =
      coinAvg K (fun c => a - b * X c - d * Y c) - coinAvg K (fun _ => e) := coinAvg_sub K _ _
  have h2 : coinAvg K (fun c => a - b * X c - d * Y c) =
      coinAvg K (fun c => a - b * X c) - coinAvg K (fun c => d * Y c) := coinAvg_sub K _ _
  have h3 : coinAvg K (fun c => a - b * X c) =
      coinAvg K (fun _ => a) - coinAvg K (fun c => b * X c) := coinAvg_sub K _ _
  rw [h1, h2, h3, coinAvg_const, coinAvg_const, coinAvg_mul, coinAvg_mul]

end Real

/-! ### The chain bound -/

section Chain

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- The coin-averaged mean of a function of the state after j steps. -/
def EH (ρ : Measure Film) (r : Time) (A : ℝ) (s₀ : PState) (N : ℕ) (φ : PState → ℝ) (j : ℕ) :
    ℝ :=
  coinAvg N (fun c => ∫ f, φ (pchain r A s₀ (winsAt r N 0 f) c j) ∂ρ)

lemma ys_le (r : Time) (β M : ℝ) (s : PState) : |ys β M s| ≤ 1 + Qs r β M s := by
  unfold Qs
  have h1 : |ys β M s| ≤ 1 + ys β M s ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (ys β M s)]
  nlinarith [sq_nonneg (xs r s)]

lemma ys_int (hcρ : MarkedClocks α ρ frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp ρ r A β M C₃) (s₀ : PState) (c : ℕ → Bool) {N j : ℕ} (hj : j ≤ N) :
    Integrable (fun f => |ys β M (pchain r A s₀ (winsAt r N 0 f) c j)|) ρ := by
  have hQ := ch_moments hcρ hH s₀ c N j hj
  have hm : Measurable fun f => |ys β M (pchain r A s₀ (winsAt r N 0 f) c j)| := by
    have h := continuous_abs.measurable.comp ((ys_meas β M).comp (xch_meas r A s₀ c N 0 j))
    exact h
  refine ((integrable_const (1:ℝ)).add hQ).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun f => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact ys_le r β M _

lemma phiS_int (hcρ : MarkedClocks α ρ frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp ρ r A β M C₃) (s₀ : PState) (c : ℕ → Bool) {N j : ℕ} (hj : j ≤ N) :
    Integrable (fun f => PhiS r β M (pchain r A s₀ (winsAt r N 0 f) c j)) ρ := by
  have hQ := ch_moments hcρ hH s₀ c N j hj
  have hm : Measurable fun f => PhiS r β M (pchain r A s₀ (winsAt r N 0 f) c j) :=
    (PhiS_meas r β M).comp (xch_meas r A s₀ c N 0 j)
  refine ((hQ.const_mul 4).add (integrable_const (4:ℝ))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun f => ?_)
  rw [Real.norm_eq_abs]
  have := Phi_abs_le r β M (pchain r A s₀ (winsAt r N 0 f) c j)
  show _ ≤ 4 * Qs r β M (pchain r A s₀ (winsAt r N 0 f) c j) + 4
  linarith

omit [IsProbabilityMeasure ρ] in
lemma gd_int [IsFiniteMeasure ρ] {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp ρ r A β M C₃) (s₀ : PState) (c : ℕ → Bool) (N j : ℕ) :
    Integrable (fun f => gd r A β M (pchain r A s₀ (winsAt r N 0 f) c j)) ρ := by
  have hr : 0 < (r:ℝ) := by linarith [hH.1]
  have hA := hH.2.1
  have hm : Measurable fun f => gd r A β M (pchain r A s₀ (winsAt r N 0 f) c j) :=
    (gd_meas r A β M).comp (xch_meas r A s₀ c N 0 j)
  refine (integrable_const (1 / (4 * A))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun f => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gd_nn hr hA β M _)]
  exact gd_le hr hA β M _

/-- Ê Φ(z_j) ≤ Φ(z₀) for j ≤ N (the drift is nonnegative). -/
lemma phi_avg_le (hcρ : MarkedClocks α ρ frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp ρ r A β M C₃) (s₀ : PState) {N j : ℕ} (hj : j ≤ N) :
    EH ρ r A s₀ N (PhiS r β M) j ≤ PhiS r β M s₀ := by
  have hr : 0 < (r:ℝ) := by linarith [hH.1]
  have ht : EH ρ r A s₀ N (PhiS r β M) j + ∑ i ∈ range j, EH ρ r A s₀ N (gd r A β M) i ≤
      PhiS r β M s₀ := ch_tele hcρ hH s₀ N j hj
  have hs : 0 ≤ ∑ i ∈ range j, EH ρ r A s₀ N (gd r A β M) i :=
    sum_nonneg fun i _ => coinAvg_nonneg N fun c =>
      integral_nonneg fun f => gd_nn hr hH.2.1 β M _
  linarith

/-- The lower bound of the drift at one step. -/
theorem gd_lower (hcρ : MarkedClocks α ρ frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp ρ r A β M C₃) {b₀ : ℤ} (hb : 0 ≤ b₀) {N i : ℕ} (hi : i ≤ N)
    {Ybar Φ0 R R' : ℝ}
    (hY : ∀ c : ℕ → Bool,
      ∫ f, |ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i)| ∂ρ ≤ Ybar)
    (hΦ0 : PhiS r β M (0, b₀, 0) ≤ Φ0) (hR : 1 < R) (hR' : 0 < R') :
    A / (4 * (R ^ 2 + R' ^ 2)) / R * xs r (0, b₀, 0) -
        A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) * Φ0 -
        (A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
          A / (4 * (R ^ 2 + R' ^ 2)) / R') * Ybar -
        A / (4 * (R ^ 2 + R' ^ 2)) * (A + 1 / Real.log R) / R ≤
      EH ρ r A (0, b₀, 0) N (gd r A β M) i := by
  have h1 := hH.1
  have hr : 0 < (r:ℝ) := by linarith
  have hA := hH.2.1
  have hL : 0 < Real.log R := Real.log_pos hR
  have hR0 : 0 < R := by linarith
  have hg0 : 0 ≤ A / (4 * (R ^ 2 + R' ^ 2)) := by positivity
  have hk2 : 0 ≤ A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) := by positivity
  have hk3 : 0 ≤ A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
      A / (4 * (R ^ 2 + R' ^ 2)) / R' := by
    have := Real.pi_pos; positivity
  -- one coin word
  have hc : ∀ c : ℕ → Bool,
      A / (4 * (R ^ 2 + R' ^ 2)) / R * xs r (0, b₀, 0) -
        A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) *
          ∫ f, PhiS r β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) ∂ρ -
        (A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
          A / (4 * (R ^ 2 + R' ^ 2)) / R') *
          ∫ f, |ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i)| ∂ρ -
        A / (4 * (R ^ 2 + R' ^ 2)) * (A + 1 / Real.log R) / R ≤
      ∫ f, gd r A β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) ∂ρ := by
    intro c
    have hord := order_ae hcρ r A (0, b₀, 0) c N N 0 hb
    have dg := dgap hcρ h1 A (0, b₀, 0) c N 0 hi
    have ix : Integrable (fun f => xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i)) ρ :=
      dg.1.div_const (r:ℝ)
    have ex : ∫ f, xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) ∂ρ = xs r (0, b₀, 0) := by
      show ∫ f, (((pchain r A (0, b₀, 0) (winsAt r N 0 f) c i).2.1 -
        (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i).1 : ℤ) : ℝ) / r ∂ρ = _
      rw [integral_div, dg.2]
      rfl
    have iP := phiS_int hcρ hH (0, b₀, 0) c hi
    have iy := ys_int hcρ hH (0, b₀, 0) c hi
    have ig := gd_int hH (0, b₀, 0) c N i
    have i1 : Integrable (fun f =>
        A / (4 * (R ^ 2 + R' ^ 2)) / R * xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) -
        A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) *
          PhiS r β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i)) ρ :=
      (ix.const_mul _).sub (iP.const_mul _)
    have i2 : Integrable (fun f =>
        A / (4 * (R ^ 2 + R' ^ 2)) / R * xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) -
        A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) *
          PhiS r β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) -
        (A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
          A / (4 * (R ^ 2 + R' ^ 2)) / R') *
          |ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i)|) ρ :=
      i1.sub (iy.const_mul _)
    have i3 : Integrable (fun f =>
        A / (4 * (R ^ 2 + R' ^ 2)) / R * xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) -
        A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) *
          PhiS r β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) -
        (A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
          A / (4 * (R ^ 2 + R' ^ 2)) / R') *
          |ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i)| -
        A / (4 * (R ^ 2 + R' ^ 2)) * (A + 1 / Real.log R) / R) ρ :=
      i2.sub (integrable_const _)
    have hmono := integral_mono_ae i3 ig (by
      filter_upwards [hord] with f hf
      have hab := hf i hi
      have hx0 : 0 ≤ xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) := by
        unfold xs
        apply div_nonneg _ hr.le
        have : (0:ℤ) ≤ (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i).2.1 -
          (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i).1 := by omega
        exact_mod_cast this
      have hG : A < xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) →
          gd r A β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) =
            xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) /
              (4 * (xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) ^ 2 +
                ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) ^ 2)) := by
        intro hxA
        have hnf : pchain r A (0, b₀, 0) (winsAt r N 0 f) c i ∉ frozen r A := by
          intro hfz
          have h' : (((pchain r A (0, b₀, 0) (winsAt r N 0 f) c i).2.1 -
              (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i).1 : ℤ) : ℝ) ≤ A * r := hfz
          have h'' : xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) ≤ A := by
            unfold xs; rw [div_le_iff₀ hr]; exact h'
          linarith
        classical
        simp only [gd, hnf, ↓reduceIte]
      have hp := pt_bound hx0 hA hR hR'
        (phi_lower hx0 (ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i)))
        (gd_nn hr hA β M _) hG
      have e : A / (4 * (R ^ 2 + R' ^ 2)) / R *
            xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) -
          A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) *
            PhiS r β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) -
          (A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
            A / (4 * (R ^ 2 + R' ^ 2)) / R') *
            |ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i)| -
          A / (4 * (R ^ 2 + R' ^ 2)) * (A + 1 / Real.log R) / R =
          A / (4 * (R ^ 2 + R' ^ 2)) *
            ((xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) - A -
              (Phi (xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i))
                (ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i)) +
                Real.pi / 2 * |ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i)| + 1) /
                Real.log R) / R -
              |ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i)| / R') := by
        unfold PhiS
        field_simp
        ring
      rw [e]
      exact hp)
    rw [integral_sub i2 (integrable_const _), integral_sub i1 (iy.const_mul _),
      integral_sub (ix.const_mul _) (iP.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul, ex] at hmono
    exact hmono
  have hm := coinAvg_mono N hc
  rw [coinAvg_aff] at hm
  have hP := phi_avg_le hcρ hH (0, b₀, 0) hi
  have hy : coinAvg N (fun c =>
      ∫ f, |ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i)| ∂ρ) ≤ Ybar :=
    coinAvg_le N hY
  have hP' : coinAvg N (fun c =>
      ∫ f, PhiS r β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) ∂ρ) ≤ Φ0 :=
    hP.trans hΦ0
  have t2 := mul_le_mul_of_nonneg_left hP' hk2
  have t3 := mul_le_mul_of_nonneg_left hy hk3
  show _ ≤ coinAvg N (fun c => ∫ f, gd r A β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c i) ∂ρ)
  linarith

/-- The chain bound: N κ ≤ Φ₀ + 1 + (π/2) Ȳ. -/
theorem chain_bound (hcρ : MarkedClocks α ρ frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp ρ r A β M C₃) {b₀ : ℤ} (hb₀ : 2 * A * r ≤ (b₀:ℝ)) {N : ℕ}
    {Ybar Φ0 R R' : ℝ}
    (hY : ∀ n ≤ N, ∀ c : ℕ → Bool,
      ∫ f, |ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c n)| ∂ρ ≤ Ybar)
    (hΦ0 : PhiS r β M (0, b₀, 0) ≤ Φ0) (hR : 1 < R) (hR' : 0 < R')
    (hlog : 4 * (Φ0 + Real.pi / 2 * Ybar + 1) ≤ A * Real.log R)
    (hRY : Ybar / R' ≤ 3 * A / (8 * R)) :
    (N:ℝ) * (3 * A / (8 * R) * (A / (4 * (R ^ 2 + R' ^ 2)))) ≤
      Φ0 + 1 + Real.pi / 2 * Ybar := by
  have h1 := hH.1
  have hr : 0 < (r:ℝ) := by linarith
  have hA := hH.2.1
  have hL : 0 < Real.log R := Real.log_pos hR
  have hR0 : 0 < R := by linarith
  have hb : 0 ≤ b₀ := by
    have : (0:ℝ) ≤ b₀ := le_trans (by positivity) hb₀
    exact_mod_cast this
  have hx₀ : 2 * A ≤ xs r (0, b₀, 0) := by
    show 2 * A ≤ (((b₀ - 0 : ℤ)) : ℝ) / r
    rw [le_div_iff₀ hr, sub_zero]; linarith
  have hg0 : 0 ≤ A / (4 * (R ^ 2 + R' ^ 2)) := by positivity
  -- each step drifts by at least κ
  have hstep : ∀ i ∈ range N,
      3 * A / (8 * R) * (A / (4 * (R ^ 2 + R' ^ 2))) ≤
        EH ρ r A (0, b₀, 0) N (gd r A β M) i := by
    intro i hi
    have hiN : i ≤ N := (mem_range.mp hi).le
    have hg := gd_lower hcρ hH hb hiN (hY i hiN) hΦ0 hR hR'
    refine le_trans ?_ hg
    have e : A / (4 * (R ^ 2 + R' ^ 2)) / R * xs r (0, b₀, 0) -
        A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) * Φ0 -
        (A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
          A / (4 * (R ^ 2 + R' ^ 2)) / R') * Ybar -
        A / (4 * (R ^ 2 + R' ^ 2)) * (A + 1 / Real.log R) / R =
        A / (4 * (R ^ 2 + R' ^ 2)) *
          ((xs r (0, b₀, 0) - A - (Φ0 + Real.pi / 2 * Ybar + 1) / Real.log R) / R -
            Ybar / R') := by
      field_simp
      ring
    rw [e, mul_comm (3 * A / (8 * R))]
    refine mul_le_mul_of_nonneg_left ?_ hg0
    have hT : (Φ0 + Real.pi / 2 * Ybar + 1) / Real.log R ≤ A / 4 := by
      rw [div_le_iff₀ hL]; linarith
    have h2 : 3 * A / 4 / R ≤ (xs r (0, b₀, 0) - A -
        (Φ0 + Real.pi / 2 * Ybar + 1) / Real.log R) / R :=
      div_le_div_of_nonneg_right (by linarith) hR0.le
    have e2 : 3 * A / 4 / R - 3 * A / (8 * R) = 3 * A / (8 * R) := by
      field_simp; ring
    linarith
  have hsum : (N:ℝ) * (3 * A / (8 * R) * (A / (4 * (R ^ 2 + R' ^ 2)))) ≤
      ∑ i ∈ range N, EH ρ r A (0, b₀, 0) N (gd r A β M) i := by
    have h := sum_le_sum hstep
    rw [sum_const, card_range, nsmul_eq_mul] at h
    exact h
  -- the final Φ is bounded below
  have hlow : -1 - Real.pi / 2 * Ybar ≤ EH ρ r A (0, b₀, 0) N (PhiS r β M) N := by
    apply le_coinAvg
    intro c
    have hord := order_ae hcρ r A (0, b₀, 0) c N N 0 hb
    have iP := phiS_int hcρ hH (0, b₀, 0) c (le_refl N)
    have iy := ys_int hcρ hH (0, b₀, 0) c (le_refl N)
    have i1 : Integrable (fun f => -1 - Real.pi / 2 *
        |ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c N)|) ρ :=
      (integrable_const (-1:ℝ)).sub (iy.const_mul _)
    have hm := integral_mono_ae i1 iP (by
      filter_upwards [hord] with f hf
      have hab := hf N le_rfl
      have hx0 : 0 ≤ xs r (pchain r A (0, b₀, 0) (winsAt r N 0 f) c N) := by
        unfold xs
        apply div_nonneg _ hr.le
        have : (0:ℤ) ≤ (pchain r A (0, b₀, 0) (winsAt r N 0 f) c N).2.1 -
          (pchain r A (0, b₀, 0) (winsAt r N 0 f) c N).1 := by omega
        exact_mod_cast this
      have h2 := phi_lower hx0 (ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c N))
      have h3 := xlogx_ge hx0
      show _ ≤ Phi _ _
      linarith)
    rw [integral_sub (integrable_const _) (iy.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hm
    have hy := hY N le_rfl c
    have : Real.pi / 2 * ∫ f, |ys β M (pchain r A (0, b₀, 0) (winsAt r N 0 f) c N)| ∂ρ ≤
        Real.pi / 2 * Ybar := mul_le_mul_of_nonneg_left hy (by linarith [Real.pi_pos])
    linarith
  have ht : EH ρ r A (0, b₀, 0) N (PhiS r β M) N +
      ∑ i ∈ range N, EH ρ r A (0, b₀, 0) N (gd r A β M) i ≤ PhiS r β M (0, b₀, 0) :=
    ch_tele hcρ hH (0, b₀, 0) N N le_rfl
  linarith

end Chain

/-! ### E:power-edge-small on the film -/

section Film

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- E(X − a)² = Var X + (E X − a)². -/
lemma sq_split {X : Film → ℝ} (hX : MemLp X 2 ρ) (a : ℝ) :
    ∫ f, (X f - a) ^ 2 ∂ρ = variance X ρ + ((∫ f, X f ∂ρ) - a) ^ 2 := by
  rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
  have iX : Integrable X ρ := hX.integrable one_le_two
  have i2 : Integrable (fun f => (X f - ∫ g, X g ∂ρ) ^ 2) ρ :=
    (hX.sub (memLp_const (∫ g, X g ∂ρ))).integrable_sq
  have iL : Integrable (fun f => 2 * ((∫ g, X g ∂ρ) - a) * X f) ρ := iX.const_mul _
  have e : (fun f => (X f - a) ^ 2) = fun f => (X f - ∫ g, X g ∂ρ) ^ 2 +
      (2 * ((∫ g, X g ∂ρ) - a) * X f +
        (((∫ g, X g ∂ρ) - a) ^ 2 - 2 * ((∫ g, X g ∂ρ) - a) * ∫ g, X g ∂ρ)) := by
    funext f; ring
  have iL2 : Integrable (fun f => 2 * ((∫ g, X g ∂ρ) - a) * X f +
      (((∫ g, X g ∂ρ) - a) ^ 2 - 2 * ((∫ g, X g ∂ρ) - a) * ∫ g, X g ∂ρ)) ρ :=
    iL.add (integrable_const _)
  rw [e, integral_add i2 iL2, integral_add iL (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  ring

/-- E:power-edge-small (L:power-edge-two) on the film model. -/
theorem small_film (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T →
      ∫ f, (flat frames flags r 0 f - (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2 ∂ρ ≤
        ε * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2 := by
  obtain ⟨A₀, hA₀, hmart⟩ := edge_mart hcρ hα
  obtain ⟨β, C₃, r₀m, hβ, hC₃, hm⟩ := hmart (ε / 2) (by positivity)
  obtain ⟨Cw, r₀w, hCw, hrw⟩ := edge_rewards hcρ hα hedge
  obtain ⟨C₁, -, hdef⟩ := scoreDeficit α hα 0 le_rfl
  -- the constants, in the order of the statement
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = max (max A₀ (3200 * C₃)) 1 := ⟨_, rfl⟩
  have hAA₀ : A₀ ≤ A := by rw [hAd]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hAC : 3200 * C₃ ≤ A := by rw [hAd]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hA1 : 1 ≤ A := by rw [hAd]; exact le_max_right _ _
  have hA : 0 < A := by linarith
  obtain ⟨Yb, hYd⟩ : ∃ Y : ℝ, Y = β * (Cw * (2 * A + 2) + 2) := ⟨_, rfl⟩
  have hYb : 0 < Yb := by rw [hYd]; positivity
  obtain ⟨Φ0, hΦd⟩ : ∃ Φ : ℝ, Φ = (2 * A + 1) ^ 2 := ⟨_, rfl⟩
  have hΦ0 : 0 ≤ Φ0 := by rw [hΦd]; positivity
  have hpi := Real.pi_pos
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = Real.exp (4 * (Φ0 + Real.pi / 2 * Yb + 1) / A + 1) := ⟨_, rfl⟩
  have hR : 1 < R := by
    rw [hRd, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by positivity)
  have hR0 : 0 < R := by linarith
  have hlog : 4 * (Φ0 + Real.pi / 2 * Yb + 1) ≤ A * Real.log R := by
    rw [hRd, Real.log_exp, mul_add A, mul_div_cancel₀ _ hA.ne']
    linarith
  obtain ⟨R', hR'd⟩ : ∃ R' : ℝ, R' = 8 * R * Yb / (3 * A) := ⟨_, rfl⟩
  have hR' : 0 < R' := by rw [hR'd]; positivity
  have hRY : Yb / R' ≤ 3 * A / (8 * R) := by
    rw [hR'd]; apply le_of_eq; field_simp
  obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = 3 * A / (8 * R) * (A / (4 * (R ^ 2 + R' ^ 2))) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκd]; positivity
  obtain ⟨N, hNd⟩ : ∃ N : ℕ, N = ⌊(Φ0 + 1 + Real.pi / 2 * Yb) / κ⌋₊ + 1 := ⟨_, rfl⟩
  have hNc : (N:ℝ) = (⌊(Φ0 + 1 + Real.pi / 2 * Yb) / κ⌋₊ : ℝ) + 1 := by
    rw [hNd]; push_cast; ring
  have hN : Φ0 + 1 + Real.pi / 2 * Yb < N * κ := by
    have h := Nat.lt_floor_add_one ((Φ0 + 1 + Real.pi / 2 * Yb) / κ)
    rw [← hNc, div_lt_iff₀ hκ] at h
    exact h
  have hN1 : (1:ℝ) ≤ N := by
    have : (0:ℝ) ≤ (⌊(Φ0 + 1 + Real.pi / 2 * Yb) / κ⌋₊ : ℝ) := Nat.cast_nonneg _
    rw [hNc]; linarith
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = min (1 / (N:ℝ)) (Real.sqrt (ε / 2)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by
    rw [hθd]; exact lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))
  have hθN : θ * N ≤ 1 := by
    have : θ ≤ 1 / (N:ℝ) := by rw [hθd]; exact min_le_left _ _
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hθ2 : θ ^ 2 ≤ ε / 2 := by
    have h : θ ≤ Real.sqrt (ε / 2) := by rw [hθd]; exact min_le_right _ _
    calc θ ^ 2 ≤ Real.sqrt (ε / 2) ^ 2 := pow_le_pow_left₀ hθ.le h 2
      _ = ε / 2 := Real.sq_sqrt (by positivity)
  obtain ⟨r₀θ, hmean⟩ := mean_film hcρ hα hedge hθ
  refine ⟨max (max r₀m r₀w) (max r₀θ 1), fun r hr T hT => ?_⟩
  have hrm : r₀m ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hrw' : r₀w ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrθ : r₀θ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have h1 : (1:ℝ) ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hr0 : 0 < (r:ℝ) := by linarith
  have hM1 := Mr_ge_one (ρ := ρ) (T := T) h1
  have hM : 0 < Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r := by linarith
  -- the mean
  have hδ0 : 0 ≤ (r:ℝ) * velocity ρ frames (marks ∘ flags) 0 -
      ∫ f, flat frames flags r 0 f ∂ρ := ((hdef Film ρ frames flags hcρ 0 (by simp) 0 r).2).1
  have hδ := hmean r hrθ T hT
  have epf : ∫ f, prof r 0 f ∂ρ = ∫ f, flat frames flags r 0 f ∂ρ := prof_mean_flat hcρ r
  -- the variance is small
  have hvar : variance (prof r 0) ρ <
      ε / 2 * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have hH : ChainHyp ρ r A β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r)
        C₃ := ⟨h1, hA, hAC, hC₃.le, fun a b hab => hm r hrm T hT hcon A hAA₀ a b hab⟩
    have hb₀ : 2 * A * r ≤ ((⌈2 * A * r⌉ : ℤ) : ℝ) := Int.le_ceil _
    have hb₁ : ((⌈2 * A * r⌉ : ℤ) : ℝ) < 2 * A * r + 1 := Int.ceil_lt_add_one _
    have hb0 : (0:ℤ) ≤ ⌈2 * A * r⌉ := by
      have : (0:ℝ) ≤ ((⌈2 * A * r⌉ : ℤ) : ℝ) := le_trans (by positivity) hb₀
      exact_mod_cast this
    have hx1 : ((⌈2 * A * r⌉ - 0 : ℤ) : ℝ) / r ≤ 2 * A + 1 := by
      rw [sub_zero, div_le_iff₀ hr0]; nlinarith
    have hx0 : 0 ≤ ((⌈2 * A * r⌉ - 0 : ℤ) : ℝ) / r := by
      rw [sub_zero]; exact div_nonneg (le_trans (by positivity) hb₀) hr0.le
    have hY : ∀ n ≤ N, ∀ c : ℕ → Bool,
        ∫ f, |ys β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r)
          (pchain r A (0, ⌈2 * A * r⌉, 0) (winsAt r N 0 f) c n)| ∂ρ ≤ Yb := by
      intro n hn c
      have h := hrw r hrw' T hT A β hβ.le 0 ⌈2 * A * r⌉ hb0 N n hn c
      refine h.trans ?_
      rw [epf, hYd]
      refine mul_le_mul_of_nonneg_left ?_ hβ.le
      have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
      have t1 : Cw * (1 + ((⌈2 * A * r⌉ - 0 : ℤ) : ℝ) / r) ≤ Cw * (2 * A + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hCw.le
      have t2 : 2 * n * ((r:ℝ) * velocity ρ frames (marks ∘ flags) 0 -
          ∫ f, flat frames flags r 0 f ∂ρ) /
            Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ≤ 2 := by
        rw [div_le_iff₀ hM]
        have u1 : (n:ℝ) * ((r:ℝ) * velocity ρ frames (marks ∘ flags) 0 -
            ∫ f, flat frames flags r 0 f ∂ρ) ≤ N * ((r:ℝ) * velocity ρ frames (marks ∘ flags) 0 -
            ∫ f, flat frames flags r 0 f ∂ρ) := mul_le_mul_of_nonneg_right hn' hδ0
        have u2 : (N:ℝ) * ((r:ℝ) * velocity ρ frames (marks ∘ flags) 0 -
            ∫ f, flat frames flags r 0 f ∂ρ) ≤
            N * (θ * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) :=
          mul_le_mul_of_nonneg_left hδ (by linarith)
        have u3 : (N:ℝ) * (θ * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) ≤
            Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r := by
          have := mul_le_mul_of_nonneg_right hθN hM.le
          linarith
        linarith
      linarith
    have hΦ : PhiS r β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r)
        (0, ⌈2 * A * r⌉, 0) ≤ Φ0 := by
      have e : PhiS r β (Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r)
          (0, ⌈2 * A * r⌉, 0) = Phi (((⌈2 * A * r⌉ - 0 : ℤ) : ℝ) / r) 0 := by
        simp [PhiS, xs, ys]
      rw [e, phi_real hx0, hΦd]
      calc _ ≤ (((⌈2 * A * r⌉ - 0 : ℤ) : ℝ) / r) ^ 2 := xlogx_le_sq hx0
        _ ≤ (2 * A + 1) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
    have hc := chain_bound hcρ hH hb₀ hY hΦ hR hR' hlog hRY
    rw [← hκd] at hc
    linarith
  -- assemble: E(f − r v)² = Var + δ²
  have hL2 := prof_memLp hcρ hα h1 hT 0
  have e1 : ∫ f, (flat frames flags r 0 f - (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2 ∂ρ =
      ∫ f, (prof r 0 f - (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2 ∂ρ := by
    refine integral_congr_ae ?_
    filter_upwards [film_ready hcρ] with f hf
    rw [prof_flat hf r 0]
  rw [e1, sq_split hL2, epf]
  have hsq : ((∫ f, flat frames flags r 0 f ∂ρ) - (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2
      ≤ ε / 2 * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2 := by
    have e : ((∫ f, flat frames flags r 0 f ∂ρ) - (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2
        = ((r:ℝ) * velocity ρ frames (marks ∘ flags) 0 - ∫ f, flat frames flags r 0 f ∂ρ) ^ 2 := by
      ring
    rw [e]
    calc _ ≤ (θ * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r) ^ 2 :=
          pow_le_pow_left₀ hδ0 hδ 2
      _ = θ ^ 2 * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hθ2 (by positivity)
  linarith

/-- E:power-edge-small at every centre y, by translation in law. -/
theorem small_film_at (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T → ∀ y : ℤ,
      ∫ f, (flat frames flags r y f - (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2 ∂ρ ≤
        ε * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2 := by
  obtain ⟨r₀, h⟩ := small_film hcρ hα hedge hε
  refine ⟨r₀, fun r hr T hT y => ?_⟩
  have hΦ : Measurable fun g : ℤ → ℝ =>
      (g 0 - (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2 := by fun_prop
  have hs := prof_shift hcρ r y hΦ
  have e : ∀ z : ℤ, ∫ f, (flat frames flags r z f -
      (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2 ∂ρ =
      ∫ f, (prof r z f - (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2 ∂ρ := fun z => by
    refine integral_congr_ae ?_
    filter_upwards [film_ready hcρ] with f hf
    rw [prof_flat hf r z]
  have hy : ∫ f, (prof r y f - (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2 ∂ρ =
      ∫ f, (prof r 0 f - (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2 ∂ρ := by
    simpa only [zero_add] using hs
  rw [e y, hy, ← e 0]
  exact h r hr T hT

end Film

/-! ### E:power-edge-small on Ω -/

section Omega

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- E:power-edge-small on Ω: ‖f_r(0) − r v‖₂ = o(M_r), uniformly in T ≥ r. -/
theorem edge_small (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℝ, ∀ r : Time, r₀ ≤ r → ∀ T : ℝ, (r:ℝ) ≤ T →
      ∫ ω, (flat N B r 0 ω - (r:ℝ) * velocity P N (marks ∘ B) 0) ^ 2 ∂P ≤
        ε * Mr P N B (velocity P N (marks ∘ B) 0) T r ^ 2 := by
  obtain ⟨ρ, hρ, hcρ, g, hg, htape⟩ := build_model hc
  have hv := velocity_model hc hcρ
  have hedgeρ : ∀ u, velocity ρ frames (marks ∘ flags) u =
      velocity ρ frames (marks ∘ flags) 0 + α * |u| := by
    intro u; rw [← hv]; exact hedge u
  obtain ⟨r₀, hr₀⟩ := small_film hcρ hα hedgeρ hε
  refine ⟨r₀, fun r hr T hrT => ?_⟩
  rw [hv, Mr_model hcρ hg htape]
  have e : ∫ ω, (flat N B r 0 ω - (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2 ∂P =
      ∫ f, (flat frames flags r 0 f - (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2 ∂ρ :=
    record_integral hg htape
      (fun n m => (lineScore n m 0 (initialWindow r) .output 0 -
        (r:ℝ) * velocity ρ frames (marks ∘ flags) 0) ^ 2)
      (((flat_aemeas hcρ r 0).sub_const _).pow_const 2).aestronglyMeasurable
  rw [e]
  exact hr₀ r hr T hrT

end Omega

end TetrominoDeposition.Cell.Edge
