/-
Le Chen. The edge, module 16: E:power-edge-small, the second moment of the
flat score is o(M_r²) with a first age before the fraction.
-/
module

public import TetrominoDeposition.Mix.Edge.Chain
public import TetrominoDeposition.Cell.Edge.HalfPlane

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

variable {α : unitInterval} {P : Measure Film} [IsProbabilityMeasure P]

lemma ys_le (α : unitInterval) (r : Time) (β M : ℝ) (s : PState) : |ys β M s| ≤ 1 + Qs α r β M s
    := by
  unfold Qs
  have h1 : |ys β M s| ≤ 1 + ys β M s ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (ys β M s)]
  nlinarith [sq_nonneg (xs α r s)]

lemma ys_int (hcP : MarkedClocks α P frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp α P r A β M C₃) (s₀ : PState) (c : ℕ → Bool) {N j : ℕ} (hj : j ≤ N) :
    Integrable (fun f => |ys β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j)|) P := by
  have hQ := ch_moments hcP hH s₀ c N j hj
  have hm : Measurable fun f => |ys β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j)| := by
    have h := continuous_abs.measurable.comp ((ys_meas β M).comp (xch_meas r (A * α) s₀ c N 0 j))
    exact h
  refine ((integrable_const (1:ℝ)).add hQ).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun f => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact ys_le α r β M _

lemma phiS_int (hcP : MarkedClocks α P frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp α P r A β M C₃) (s₀ : PState) (c : ℕ → Bool) {N j : ℕ} (hj : j ≤ N) :
    Integrable (fun f => PhiS α r β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j)) P := by
  have hQ := ch_moments hcP hH s₀ c N j hj
  have hm : Measurable fun f => PhiS α r β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j) :=
    (PhiS_meas α r β M).comp (xch_meas r (A * α) s₀ c N 0 j)
  refine ((hQ.const_mul 4).add (integrable_const (4:ℝ))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun f => ?_)
  rw [Real.norm_eq_abs]
  have := Phi_abs_le α r β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j)
  show _ ≤ 4 * Qs α r β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j) + 4
  linarith

omit [IsProbabilityMeasure P] in
lemma gd_int [IsFiniteMeasure P] {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp α P r A β M C₃) (s₀ : PState) (c : ℕ → Bool) (N j : ℕ) :
    Integrable (fun f => gd α r A β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j)) P := by
  have hr : 0 < (α:ℝ) * r := by linarith [hH.1]
  have hA := hH.2.1
  have hm : Measurable fun f => gd α r A β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j) :=
    (gd_meas α r A β M).comp (xch_meas r (A * α) s₀ c N 0 j)
  refine (integrable_const (1 / (4 * A))).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun f => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gd_nn hr hA β M _)]
  exact gd_le hr hA β M _

/-- Ê Φ(z_j) ≤ Φ(z₀) for j ≤ N (the drift is nonnegative). -/
lemma phi_avg_le (hcP : MarkedClocks α P frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp α P r A β M C₃) (s₀ : PState) {N j : ℕ} (hj : j ≤ N) :
    EH P r (A * α) s₀ N (PhiS α r β M) j ≤ PhiS α r β M s₀ := by
  have hr : 0 < (α:ℝ) * r := by linarith [hH.1]
  have ht : EH P r (A * α) s₀ N (PhiS α r β M) j + ∑ i ∈ range j, EH P r (A * α) s₀ N
      (gd α r A β M) i ≤
      PhiS α r β M s₀ := ch_tele hcP hH s₀ N j hj
  have hs : 0 ≤ ∑ i ∈ range j, EH P r (A * α) s₀ N (gd α r A β M) i :=
    sum_nonneg fun i _ => coinAvg_nonneg N fun c =>
      integral_nonneg fun f => gd_nn hr hH.2.1 β M _
  linarith

/-- The lower bound of the drift at one step. -/
theorem gd_lower (hcP : MarkedClocks α P frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp α P r A β M C₃) {b₀ : ℤ} (hb : 0 ≤ b₀) {N i : ℕ} (hi : i ≤ N)
    {Ybar Φ0 R R' : ℝ}
    (hY : ∀ c : ℕ → Bool,
      ∫ f, |ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i)| ∂P ≤ Ybar)
    (hΦ0 : PhiS α r β M (0, b₀, 0) ≤ Φ0) (hR : 1 < R) (hR' : 0 < R') :
    A / (4 * (R ^ 2 + R' ^ 2)) / R * xs α r (0, b₀, 0) -
        A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) * Φ0 -
        (A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
          A / (4 * (R ^ 2 + R' ^ 2)) / R') * Ybar -
        A / (4 * (R ^ 2 + R' ^ 2)) * (A + 1 / Real.log R) / R ≤
      EH P r (A * α) (0, b₀, 0) N (gd α r A β M) i := by
  have h1 := hH.1
  have hr : 0 < (α:ℝ) * r := by linarith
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
      A / (4 * (R ^ 2 + R' ^ 2)) / R * xs α r (0, b₀, 0) -
        A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) *
          ∫ f, PhiS α r β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) ∂P -
        (A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
          A / (4 * (R ^ 2 + R' ^ 2)) / R') *
          ∫ f, |ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i)| ∂P -
        A / (4 * (R ^ 2 + R' ^ 2)) * (A + 1 / Real.log R) / R ≤
      ∫ f, gd α r A β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) ∂P := by
    intro c
    have hord := order_ae hcP r (A * α) (0, b₀, 0) c N N 0 hb
    have dg := dgap hcP (phys_ge h1) (A * α) (0, b₀, 0) c N 0 hi
    have ix : Integrable (fun f => xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i)) P :=
      dg.1.div_const ((α:ℝ) * r)
    have ex : ∫ f, xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) ∂P = xs α r
        (0, b₀, 0) := by
      show ∫ f, (((pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i).2.1 -
        (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i).1 : ℤ) : ℝ) / (α * r) ∂P = _
      rw [integral_div, dg.2]
      rfl
    have iP := phiS_int hcP hH (0, b₀, 0) c hi
    have iy := ys_int hcP hH (0, b₀, 0) c hi
    have ig := gd_int hH (0, b₀, 0) c N i
    have i1 : Integrable (fun f =>
        A / (4 * (R ^ 2 + R' ^ 2)) / R * xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) -
        A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) *
          PhiS α r β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i)) P :=
      (ix.const_mul _).sub (iP.const_mul _)
    have i2 : Integrable (fun f =>
        A / (4 * (R ^ 2 + R' ^ 2)) / R * xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) -
        A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) *
          PhiS α r β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) -
        (A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
          A / (4 * (R ^ 2 + R' ^ 2)) / R') *
          |ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i)|) P :=
      i1.sub (iy.const_mul _)
    have i3 : Integrable (fun f =>
        A / (4 * (R ^ 2 + R' ^ 2)) / R * xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) -
        A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) *
          PhiS α r β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) -
        (A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
          A / (4 * (R ^ 2 + R' ^ 2)) / R') *
          |ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i)| -
        A / (4 * (R ^ 2 + R' ^ 2)) * (A + 1 / Real.log R) / R) P :=
      i2.sub (integrable_const _)
    have hmono := integral_mono_ae i3 ig (by
      filter_upwards [hord] with f hf
      have hab := hf i hi
      have hx0 : 0 ≤ xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) := by
        unfold xs
        apply div_nonneg _ hr.le
        have : (0:ℤ) ≤ (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i).2.1 -
          (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i).1 := by omega
        exact_mod_cast this
      have hG : A < xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) →
          gd α r A β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) =
            xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) /
              (4 * (xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) ^ 2 +
                ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) ^ 2)) := by
        intro hxA
        have hnf : pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i ∉ frozen r (A * α) := by
          intro hfz
          have h' : (((pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i).2.1 -
              (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i).1 : ℤ) : ℝ) ≤ A * α * r := hfz
          have h'' : xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) ≤ A := by
            unfold xs; rw [div_le_iff₀ hr]; rw [← mul_assoc]; exact h'
          linarith
        classical
        simp only [gd, hnf, ↓reduceIte]
      have hp := pt_bound hx0 hA hR hR'
        (phi_lower hx0 (ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i)))
        (gd_nn hr hA β M _) hG
      have e : A / (4 * (R ^ 2 + R' ^ 2)) / R *
            xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) -
          A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) *
            PhiS α r β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) -
          (A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
            A / (4 * (R ^ 2 + R' ^ 2)) / R') *
            |ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i)| -
          A / (4 * (R ^ 2 + R' ^ 2)) * (A + 1 / Real.log R) / R =
          A / (4 * (R ^ 2 + R' ^ 2)) *
            ((xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) - A -
              (Phi (xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i))
                (ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i)) +
                Real.pi / 2 * |ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i)| + 1) /
                Real.log R) / R -
              |ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i)| / R') := by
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
  have hP := phi_avg_le hcP hH (0, b₀, 0) hi
  have hy : coinAvg N (fun c =>
      ∫ f, |ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i)| ∂P) ≤ Ybar :=
    coinAvg_le N hY
  have hP' : coinAvg N (fun c =>
      ∫ f, PhiS α r β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c i) ∂P) ≤ Φ0 :=
    hP.trans hΦ0
  have t2 := mul_le_mul_of_nonneg_left hP' hk2
  have t3 := mul_le_mul_of_nonneg_left hy hk3
  show _ ≤ coinAvg N (fun c => ∫ f, gd α r A β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c
      i) ∂P)
  linarith

/-- The chain bound: N κ ≤ Φ₀ + 1 + (π/2) Ȳ. -/
theorem chain_bound (hcP : MarkedClocks α P frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp α P r A β M C₃) {b₀ : ℤ} (hb₀ : 2 * A * (α * r) ≤ (b₀:ℝ)) {N : ℕ}
    {Ybar Φ0 R R' : ℝ}
    (hY : ∀ n ≤ N, ∀ c : ℕ → Bool,
      ∫ f, |ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c n)| ∂P ≤ Ybar)
    (hΦ0 : PhiS α r β M (0, b₀, 0) ≤ Φ0) (hR : 1 < R) (hR' : 0 < R')
    (hlog : 4 * (Φ0 + Real.pi / 2 * Ybar + 1) ≤ A * Real.log R)
    (hRY : Ybar / R' ≤ 3 * A / (8 * R)) :
    (N:ℝ) * (3 * A / (8 * R) * (A / (4 * (R ^ 2 + R' ^ 2)))) ≤
      Φ0 + 1 + Real.pi / 2 * Ybar := by
  have h1 := hH.1
  have hr : 0 < (α:ℝ) * r := by linarith
  have hA := hH.2.1
  have hL : 0 < Real.log R := Real.log_pos hR
  have hR0 : 0 < R := by linarith
  have hb : 0 ≤ b₀ := by
    have : (0:ℝ) ≤ b₀ := le_trans (by positivity) hb₀
    exact_mod_cast this
  have hx₀ : 2 * A ≤ xs α r (0, b₀, 0) := by
    show 2 * A ≤ (((b₀ - 0 : ℤ)) : ℝ) / (α * r)
    rw [le_div_iff₀ hr, sub_zero]; linarith
  have hg0 : 0 ≤ A / (4 * (R ^ 2 + R' ^ 2)) := by positivity
  -- each step drifts by at least κ
  have hstep : ∀ i ∈ range N,
      3 * A / (8 * R) * (A / (4 * (R ^ 2 + R' ^ 2))) ≤
        EH P r (A * α) (0, b₀, 0) N (gd α r A β M) i := by
    intro i hi
    have hiN : i ≤ N := (mem_range.mp hi).le
    have hg := gd_lower hcP hH hb hiN (hY i hiN) hΦ0 hR hR'
    refine le_trans ?_ hg
    have e : A / (4 * (R ^ 2 + R' ^ 2)) / R * xs α r (0, b₀, 0) -
        A / (4 * (R ^ 2 + R' ^ 2)) / (R * Real.log R) * Φ0 -
        (A / (4 * (R ^ 2 + R' ^ 2)) * (Real.pi / 2) / (R * Real.log R) +
          A / (4 * (R ^ 2 + R' ^ 2)) / R') * Ybar -
        A / (4 * (R ^ 2 + R' ^ 2)) * (A + 1 / Real.log R) / R =
        A / (4 * (R ^ 2 + R' ^ 2)) *
          ((xs α r (0, b₀, 0) - A - (Φ0 + Real.pi / 2 * Ybar + 1) / Real.log R) / R -
            Ybar / R') := by
      field_simp
      ring
    rw [e, mul_comm (3 * A / (8 * R))]
    refine mul_le_mul_of_nonneg_left ?_ hg0
    have hT : (Φ0 + Real.pi / 2 * Ybar + 1) / Real.log R ≤ A / 4 := by
      rw [div_le_iff₀ hL]; linarith
    have h2 : 3 * A / 4 / R ≤ (xs α r (0, b₀, 0) - A -
        (Φ0 + Real.pi / 2 * Ybar + 1) / Real.log R) / R :=
      div_le_div_of_nonneg_right (by linarith) hR0.le
    have e2 : 3 * A / 4 / R - 3 * A / (8 * R) = 3 * A / (8 * R) := by
      field_simp; ring
    linarith
  have hsum : (N:ℝ) * (3 * A / (8 * R) * (A / (4 * (R ^ 2 + R' ^ 2)))) ≤
      ∑ i ∈ range N, EH P r (A * α) (0, b₀, 0) N (gd α r A β M) i := by
    have h := sum_le_sum hstep
    rw [sum_const, card_range, nsmul_eq_mul] at h
    exact h
  -- the final Φ is bounded below
  have hlow : -1 - Real.pi / 2 * Ybar ≤ EH P r (A * α) (0, b₀, 0) N (PhiS α r β M) N := by
    apply le_coinAvg
    intro c
    have hord := order_ae hcP r (A * α) (0, b₀, 0) c N N 0 hb
    have iP := phiS_int hcP hH (0, b₀, 0) c (le_refl N)
    have iy := ys_int hcP hH (0, b₀, 0) c (le_refl N)
    have i1 : Integrable (fun f => -1 - Real.pi / 2 *
        |ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c N)|) P :=
      (integrable_const (-1:ℝ)).sub (iy.const_mul _)
    have hm := integral_mono_ae i1 iP (by
      filter_upwards [hord] with f hf
      have hab := hf N le_rfl
      have hx0 : 0 ≤ xs α r (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c N) := by
        unfold xs
        apply div_nonneg _ hr.le
        have : (0:ℤ) ≤ (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c N).2.1 -
          (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c N).1 := by omega
        exact_mod_cast this
      have h2 := phi_lower hx0 (ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c N))
      have h3 := xlogx_ge hx0
      show _ ≤ Phi _ _
      linarith)
    rw [integral_sub (integrable_const _) (iy.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hm
    have hy := hY N le_rfl c
    have : Real.pi / 2 * ∫ f, |ys β M (pchain r (A * α) (0, b₀, 0) (winsAt r N 0 f) c N)| ∂P ≤
        Real.pi / 2 * Ybar := mul_le_mul_of_nonneg_left hy (by linarith [Real.pi_pos])
    linarith
  have ht : EH P r (A * α) (0, b₀, 0) N (PhiS α r β M) N +
      ∑ i ∈ range N, EH P r (A * α) (0, b₀, 0) N (gd α r A β M) i ≤ PhiS α r β M (0, b₀, 0) :=
    ch_tele hcP hH (0, b₀, 0) N N le_rfl
  linarith

/-- **E:power-edge-small, uniformly**: for every κ₀ > 0 a first age, before the fraction, after
which E(f_r(0) − r v₀)² ≤ κ₀ M_r². -/
theorem small_film {κ₀ : ℝ} (hκ₀ : 0 < κ₀) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧
    ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P] (ε K T : ℝ),
      Triple α P ε K T → ∀ r : Time, r₀ ≤ (α:ℝ) * r → (α:ℝ) * r ≤ T →
      ∫ f, (flat frames flags r 0 f - (r:ℝ) * v0 P) ^ 2 ∂P ≤ κ₀ * Mu α K r ^ 2 := by
  obtain ⟨β, C₃, r₀m, hβ, hC₃, h₀m, hm⟩ := edge_mart (c₀ := κ₀ / 2) (by positivity)
  obtain ⟨Cw, r₀w, hCw, h₀w, hrw⟩ := edge_rewards
  -- the constants, in the order of the statement
  obtain ⟨A, hAd⟩ : ∃ A : ℝ, A = max (max 2000 (3200 * C₃)) 1 := ⟨_, rfl⟩
  have hAA₀ : 2000 ≤ A := by rw [hAd]; exact (le_max_left _ _).trans (le_max_left _ _)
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
  obtain ⟨θ, hθd⟩ : ∃ θ : ℝ, θ = min (1 / (N:ℝ)) (Real.sqrt (κ₀ / 2)) := ⟨_, rfl⟩
  have hθ : 0 < θ := by
    rw [hθd]; exact lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))
  have hθN : θ * N ≤ 1 := by
    have : θ ≤ 1 / (N:ℝ) := by rw [hθd]; exact min_le_left _ _
    rw [le_div_iff₀ (by linarith)] at this; linarith
  have hθ2 : θ ^ 2 ≤ κ₀ / 2 := by
    have h : θ ≤ Real.sqrt (κ₀ / 2) := by rw [hθd]; exact min_le_right _ _
    calc θ ^ 2 ≤ Real.sqrt (κ₀ / 2) ^ 2 := pow_le_pow_left₀ hθ.le h 2
      _ = κ₀ / 2 := Real.sq_sqrt (by positivity)
  obtain ⟨r₀θ, h₀θ, hmean⟩ := edge_mean hθ
  refine ⟨max (max r₀m r₀w) r₀θ, h₀θ.trans (le_max_right _ _), fun α P _ ε K T E r hr hT => ?_⟩
  have hcP := E.clocks
  have hα := E.pos
  obtain ⟨C₁, -, hdef⟩ := scoreDeficit α hα 0 le_rfl
  have hrm : r₀m ≤ (α:ℝ) * r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hrw' : r₀w ≤ (α:ℝ) * r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrθ : r₀θ ≤ (α:ℝ) * r := (le_max_right _ _).trans hr
  have h1 : 1 ≤ (α:ℝ) * r := h₀θ.trans hrθ
  have hr0 : 0 < (α:ℝ) * r := by linarith
  have hM1 := E.scale_ge h1
  have hM : 0 < Mu α K r := by linarith
  -- the mean
  have hδ0 : 0 ≤ (r:ℝ) * v0 P -
      ∫ f, flat frames flags r 0 f ∂P := ((hdef Film P frames flags hcP 0 (by simp) 0 r).2).1
  have hδ := hmean α P ε K T E r hrθ hT
  have epf : ∫ f, prof r 0 f ∂P = ∫ f, flat frames flags r 0 f ∂P := prof_mean_flat hcP r
  -- the variance is small
  have hvar : variance (prof r 0) P <
      κ₀ / 2 * Mu α K r ^ 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have hH : ChainHyp α P r A β (Mu α K r)
        C₃ := ⟨h1, hA, hAC, hC₃.le, fun a b hab => hm α P ε K T E r hrm hT hcon A hAA₀ a b hab⟩
    have hb₀ : 2 * A * (α * r) ≤ ((⌈2 * A * (α * r)⌉ : ℤ) : ℝ) := Int.le_ceil _
    have hb₁ : ((⌈2 * A * (α * r)⌉ : ℤ) : ℝ) < 2 * A * (α * r) + 1 := Int.ceil_lt_add_one _
    have hb0 : (0:ℤ) ≤ ⌈2 * A * (α * r)⌉ := by
      have : (0:ℝ) ≤ ((⌈2 * A * (α * r)⌉ : ℤ) : ℝ) := le_trans (by positivity) hb₀
      exact_mod_cast this
    have hx1 : ((⌈2 * A * (α * r)⌉ - 0 : ℤ) : ℝ) / (α * r) ≤ 2 * A + 1 := by
      rw [sub_zero, div_le_iff₀ hr0]; nlinarith
    have hx0 : 0 ≤ ((⌈2 * A * (α * r)⌉ - 0 : ℤ) : ℝ) / (α * r) := by
      rw [sub_zero]; exact div_nonneg (le_trans (by positivity) hb₀) hr0.le
    have hY : ∀ n ≤ N, ∀ c : ℕ → Bool,
        ∫ f, |ys β (Mu α K r)
          (pchain r (A * α) (0, ⌈2 * A * (α * r)⌉, 0) (winsAt r N 0 f) c n)| ∂P ≤ Yb := by
      intro n hn c
      have h := hrw α P ε K T E r hrw' hT (A * α) β hβ.le 0 ⌈2 * A * (α * r)⌉ hb0 N n hn c
      refine h.trans ?_
      rw [epf, hYd]
      refine mul_le_mul_of_nonneg_left ?_ hβ.le
      have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
      have t1 : Cw * (1 + ((⌈2 * A * (α * r)⌉ - 0 : ℤ) : ℝ) / (α * r)) ≤ Cw * (2 * A + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hCw.le
      have t2 : 2 * n * ((r:ℝ) * v0 P -
          ∫ f, flat frames flags r 0 f ∂P) /
            Mu α K r ≤ 2 := by
        rw [div_le_iff₀ hM]
        have u1 : (n:ℝ) * ((r:ℝ) * v0 P -
            ∫ f, flat frames flags r 0 f ∂P) ≤ N * ((r:ℝ) * v0 P -
            ∫ f, flat frames flags r 0 f ∂P) := mul_le_mul_of_nonneg_right hn' hδ0
        have u2 : (N:ℝ) * ((r:ℝ) * v0 P -
            ∫ f, flat frames flags r 0 f ∂P) ≤
            N * (θ * Mu α K r) :=
          mul_le_mul_of_nonneg_left hδ (by linarith)
        have u3 : (N:ℝ) * (θ * Mu α K r) ≤
            Mu α K r := by
          have := mul_le_mul_of_nonneg_right hθN hM.le
          linarith
        linarith
      linarith
    have hΦ : PhiS α r β (Mu α K r)
        (0, ⌈2 * A * (α * r)⌉, 0) ≤ Φ0 := by
      have e : PhiS α r β (Mu α K r)
          (0, ⌈2 * A * (α * r)⌉, 0) = Phi (((⌈2 * A * (α * r)⌉ - 0 : ℤ) : ℝ) / (α * r)) 0 := by
        simp [PhiS, xs, ys]
      rw [e, phi_real hx0, hΦd]
      calc _ ≤ (((⌈2 * A * (α * r)⌉ - 0 : ℤ) : ℝ) / (α * r)) ^ 2 := xlogx_le_sq hx0
        _ ≤ (2 * A + 1) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
    have hc := chain_bound hcP hH hb₀ hY hΦ hR hR' hlog hRY
    rw [← hκd] at hc
    linarith
  -- assemble: E(f − r v)² = Var + δ²
  have hL2 := prof_memLp E h1 hT 0
  have e1 : ∫ f, (flat frames flags r 0 f - (r:ℝ) * v0 P) ^ 2 ∂P =
      ∫ f, (prof r 0 f - (r:ℝ) * v0 P) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [film_ready hcP] with f hf
    rw [prof_flat hf r 0]
  rw [e1, sq_split hL2, epf]
  have hsq : ((∫ f, flat frames flags r 0 f ∂P) - (r:ℝ) * v0 P) ^ 2
      ≤ κ₀ / 2 * Mu α K r ^ 2 := by
    have e : ((∫ f, flat frames flags r 0 f ∂P) - (r:ℝ) * v0 P) ^ 2
        = ((r:ℝ) * v0 P - ∫ f, flat frames flags r 0 f ∂P) ^ 2 := by
      ring
    rw [e]
    calc _ ≤ (θ * Mu α K r) ^ 2 :=
          pow_le_pow_left₀ hδ0 hδ 2
      _ = θ ^ 2 * Mu α K r ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hθ2 (by positivity)
  linarith

end TetrominoDeposition.Mix.Edge
