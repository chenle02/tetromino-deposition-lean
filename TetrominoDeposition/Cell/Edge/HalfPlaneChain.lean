/-
Le Chen. The edge chord, module 11 (half plane), part 3: the drift of Φ along the paired chain
(Book, Chapter 14).

The chain runs on the N windows of one film, newest first (`pwins r N f`, module 10), from a
state s₀, with a fixed coin word c. Write x = (b − a)/r (`xs`), y = β D/M (`ys`), Φ of the state
(`PhiS`), |z|² (`Qs`) and the drift weight x/(4|z|²) before stopping (`gd`, zero when stopped).

At one state (`state_step`) the coin-averaged step lowers Φ by gd (module 11, `drift_abstract`
with E:power-edge-mart in the bundle `MartAt`), and |z|² grows by at most a constant on average.
Along the chain, step j reads window j, which is independent of the state after j steps (that
state is a function of the film after the cut j): f ↦ (window j, film after the cut j) carries ρ
to pastLaw ρ r ⊗ ρ (`win_split`, from `split_film` and `late_mp`, as in module 10's `lhs_eq` and
`bot_term`). So E|z_j|² < ∞ (`ch_moments`) and, by Fubini over the product,
½ Σ_b E Φ(z_{j+1}^b) ≤ E Φ(z_j) − E gd(z_j) at each word (`ch_drift`). The coin of step j is
fair and independent of the earlier coins (`coin_fair`, module 10), so with
Ê = coinAvg N (E ·), Ê Φ(z_{j+1}) ≤ Ê Φ(z_j) − Ê gd(z_j) (`coin_step`), and by telescoping
Ê Φ(z_j) + Σ_{i<j} Ê gd(z_i) ≤ Φ(z_0) (`ch_tele`). This replaces the book's conditional
expectations E_j by total expectations.
-/
module

public import TetrominoDeposition.Cell.Edge.Rewards
public import TetrominoDeposition.Cell.Edge.HalfPlaneDrift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

/-! ### Functions of the state -/

section State

/-- The normalized separation x = (b − a)/r. -/
def xs (r : Time) (s : PState) : ℝ := ((s.2.1 - s.1 : ℤ) : ℝ) / r

/-- Φ at the state. -/
def PhiS (r : Time) (β M : ℝ) (s : PState) : ℝ := Phi (xs r s) (ys β M s)

/-- |z|² = x² + y² at the state. -/
def Qs (r : Time) (β M : ℝ) (s : PState) : ℝ := xs r s ^ 2 + ys β M s ^ 2

open Classical in
/-- The drift weight x/(4|z|²) before stopping, zero once stopped. -/
def gd (r : Time) (A β M : ℝ) (s : PState) : ℝ :=
  if s ∈ frozen r A then 0 else xs r s / (4 * (xs r s ^ 2 + ys β M s ^ 2))

lemma xs_meas (r : Time) : Measurable (xs r) := by
  have h := (measurable_of_countable fun z : ℤ × ℤ => (((z.2 - z.1 : ℤ) : ℝ)) / r).comp
    (measurable_fst.prodMk measurable_snd.fst : Measurable fun s : PState => (s.1, s.2.1))
  exact h

lemma ys_meas (β M : ℝ) : Measurable (ys β M) :=
  (measurable_snd.snd.const_mul β).div_const M

lemma PhiS_meas (r : Time) (β M : ℝ) : Measurable (PhiS r β M) := by
  have h := phi_meas.comp ((xs_meas r).prodMk (ys_meas β M))
  exact h

lemma Qs_meas (r : Time) (β M : ℝ) : Measurable (Qs r β M) :=
  ((xs_meas r).pow_const 2).add ((ys_meas β M).pow_const 2)

open Classical in
lemma gd_meas (r : Time) (A β M : ℝ) : Measurable (gd r A β M) := by
  unfold gd
  exact Measurable.ite (frozen_meas r A) measurable_const
    ((xs_meas r).div ((((xs_meas r).pow_const 2).add ((ys_meas β M).pow_const 2)).const_mul 4))

lemma Qs_nn (r : Time) (β M : ℝ) (s : PState) : 0 ≤ Qs r β M s := by
  unfold Qs; positivity

lemma act_of {r : Time} (hr : 0 < (r:ℝ)) {A : ℝ} (hA : 0 < A) {s : PState}
    (hf : s ∉ frozen r A) : A < xs r s ∧ s.1 ≤ s.2.1 ∧ A * r ≤ |((s.2.1 - s.1 : ℤ) : ℝ)| := by
  have h : A * r < ((s.2.1 - s.1 : ℤ) : ℝ) := by
    have h' : ¬ (((s.2.1 - s.1 : ℤ) : ℝ) ≤ A * r) := hf
    rw [not_le] at h'; exact h'
  refine ⟨?_, ?_, h.le.trans (le_abs_self _)⟩
  · unfold xs; rw [lt_div_iff₀ hr]; exact h
  · have h2 : (0:ℝ) < ((s.2.1 - s.1 : ℤ) : ℝ) := lt_of_le_of_lt (by positivity) h
    have h3 : (0:ℤ) < s.2.1 - s.1 := by exact_mod_cast h2
    omega

lemma gd_nn {r : Time} (hr : 0 < (r:ℝ)) {A : ℝ} (hA : 0 < A) (β M : ℝ) (s : PState) :
    0 ≤ gd r A β M s := by
  unfold gd
  split_ifs with hf
  · exact le_rfl
  · have hx := (act_of hr hA hf).1
    have : 0 < xs r s := hA.trans hx
    positivity

lemma gd_le {r : Time} (hr : 0 < (r:ℝ)) {A : ℝ} (hA : 0 < A) (β M : ℝ) (s : PState) :
    gd r A β M s ≤ 1 / (4 * A) := by
  unfold gd
  split_ifs with hf
  · positivity
  · have hx := (act_of hr hA hf).1
    have hx0 : 0 < xs r s := hA.trans hx
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (ys β M s)]

lemma pmove_xs (r : Time) (b : Bool) (G : Film) (s : PState) :
    xs r (pmove r b G s) = xs r s + stepX b r G s.1 s.2.1 := by
  simp only [xs, pmove, stepX, dpos]
  push_cast
  ring

lemma pmove_ys (r : Time) (β M : ℝ) (b : Bool) (G : Film) (s : PState) :
    ys β M (pmove r b G s) = ys β M s + stepY β M r G s.1 s.2.1 := by
  simp only [ys, pmove, stepY]
  ring

/-- E:power-edge-mart at the sites a, b (the conclusion of `edge_mart`). -/
def MartAt (ρ : Measure Film) (r : Time) (β M C₃ : ℝ) (a b : ℤ) : Prop :=
  (∀ c : Bool, ∫ G, stepX c r G a b ∂(pastLaw ρ r) = 0) ∧
  ∫ G, stepY β M r G a b ∂(pastLaw ρ r) = 0 ∧
  ∑ c : Bool, ∫ G, stepX c r G a b * stepY β M r G a b ∂(pastLaw ρ r) = 0 ∧
  (∀ c : Bool, ∫ G, stepX c r G a b ^ 2 ∂(pastLaw ρ r) + 1 ≤
    ∫ G, stepY β M r G a b ^ 2 ∂(pastLaw ρ r)) ∧
  (∀ c : Bool, ∫ G, |stepX c r G a b| ^ 3 ∂(pastLaw ρ r) ≤ C₃ ∧
    ∫ G, |stepY β M r G a b| ^ 3 ∂(pastLaw ρ r) ≤ C₃) ∧
  (∀ c : Bool, ∀ k : ℕ, k ≤ 3 →
    Integrable (fun G => |stepX c r G a b| ^ k) (pastLaw ρ r) ∧
    Integrable (fun G => |stepY β M r G a b| ^ k) (pastLaw ρ r))

/-- The hypotheses of the chain: r ≥ 1, A > 0 with A ≥ 3200 C₃ (A chosen after C₃), C₃ ≥ 0, and
E:power-edge-mart at every pair of sites at distance at least A r. -/
def ChainHyp (ρ : Measure Film) (r : Time) (A β M C₃ : ℝ) : Prop :=
  1 ≤ (r:ℝ) ∧ 0 < A ∧ 3200 * C₃ ≤ A ∧ 0 ≤ C₃ ∧
    ∀ a b : ℤ, A * r ≤ |((b - a : ℤ) : ℝ)| → MartAt ρ r β M C₃ a b

end State

/-! ### One state -/

section Step

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- One state: the steps of both tie rules are integrable in Φ and |z|², |z|² grows by at most
4(1 + C₃) on average, and the coin-averaged step lowers Φ by gd. -/
theorem state_step (hcρ : MarkedClocks α ρ frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp ρ r A β M C₃) (s : PState) :
    (∀ b : Bool, Integrable (fun G => PhiS r β M (pstep r A b G s)) (pastLaw ρ r)) ∧
    (∀ b : Bool, Integrable (fun G => Qs r β M (pstep r A b G s)) (pastLaw ρ r)) ∧
    (∀ b : Bool, ∫ G, Qs r β M (pstep r A b G s) ∂(pastLaw ρ r) ≤
      2 * Qs r β M s + 4 * (1 + C₃)) ∧
    (∫ G, PhiS r β M (pstep r A true G s) ∂(pastLaw ρ r) +
      ∫ G, PhiS r β M (pstep r A false G s) ∂(pastLaw ρ r)) / 2 ≤
      PhiS r β M s - gd r A β M s := by
  classical
  obtain ⟨h1, hA, hbig, hC, hmart⟩ := hH
  have hr : 0 < (r:ℝ) := by linarith
  by_cases hf : s ∈ frozen r A
  · have e : ∀ b G, pstep r A b G s = s := fun b G => by simp [pstep, hf]
    have eg : gd r A β M s = 0 := by simp [gd, hf]
    simp only [e, eg, integral_const, probReal_univ, one_smul, sub_zero]
    refine ⟨fun _ => integrable_const _, fun _ => integrable_const _, fun _ => ?_, by ring_nf; rfl⟩
    have := Qs_nn r β M s
    linarith
  · obtain ⟨hx, hab, hAr⟩ := act_of hr hA hf
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hmart s.1 s.2.1 hAr
    have e : ∀ b G, pstep r A b G s = pmove r b G s := fun b G => by simp [pstep, hf]
    have eg : gd r A β M s = xs r s / (4 * (xs r s ^ 2 + ys β M s ^ 2)) := by simp [gd, hf]
    have eP : ∀ b, (fun G => PhiS r β M (pstep r A b G s)) = fun G =>
        Phi (xs r s + stepX b r G s.1 s.2.1) (ys β M s + stepY β M r G s.1 s.2.1) := by
      intro b; funext G; rw [e, PhiS, pmove_xs, pmove_ys]
    have eQ : ∀ b, (fun G => Qs r β M (pstep r A b G s)) = fun G =>
        (xs r s + stepX b r G s.1 s.2.1) ^ 2 + (ys β M s + stepY β M r G s.1 s.2.1) ^ 2 := by
      intro b; funext G; rw [e, Qs, pmove_xs, pmove_ys]
    have hx0 : 0 < xs r s := hA.trans hx
    have hd := drift_abstract (μ := pastLaw ρ r) (fun c => stepX_meas c r s.1 s.2.1)
      (stepY_meas β M r s.1 s.2.1) (y := ys β M s) hx0 (hbig.trans hx.le) m1 m2 m3 m4 m5 m6
      (fun c => step_order hcρ c hr hab)
    -- second moments
    have iX2 : ∀ b, Integrable (fun G => stepX b r G s.1 s.2.1 ^ 2) (pastLaw ρ r) := fun b =>
      (m6 b 2 (by norm_num)).1.congr (ae_of_all _ fun G => sq_abs _)
    have iY2 : Integrable (fun G => stepY β M r G s.1 s.2.1 ^ 2) (pastLaw ρ r) :=
      (m6 true 2 (by norm_num)).2.congr (ae_of_all _ fun G => sq_abs _)
    have iY3 : Integrable (fun G => |stepY β M r G s.1 s.2.1| ^ 3) (pastLaw ρ r) :=
      (m6 true 3 le_rfl).2
    have hY2 : ∫ G, stepY β M r G s.1 s.2.1 ^ 2 ∂(pastLaw ρ r) ≤ 1 + C₃ := by
      have i1 : Integrable (fun G => (1:ℝ) + |stepY β M r G s.1 s.2.1| ^ 3) (pastLaw ρ r) :=
        (integrable_const (1:ℝ)).add iY3
      have h := integral_mono iY2 i1 fun G => by
        have := sq_abs (stepY β M r G s.1 s.2.1)
        show _ ≤ (1:ℝ) + |stepY β M r G s.1 s.2.1| ^ 3
        rcases le_total |stepY β M r G s.1 s.2.1| 1 with h | h
        · nlinarith [abs_nonneg (stepY β M r G s.1 s.2.1), pow_nonneg (abs_nonneg
            (stepY β M r G s.1 s.2.1)) 3]
        · nlinarith [abs_nonneg (stepY β M r G s.1 s.2.1)]
      rw [integral_add (integrable_const _) iY3, integral_const, probReal_univ, one_smul] at h
      linarith [(m5 true).2]
    refine ⟨fun b => by rw [eP b]; exact hd.1 b, fun b => ?_, fun b => ?_, ?_⟩
    · rw [eQ b]
      have hX := (iX2 b)
      have h2 := ((((integrable_const (2 * xs r s ^ 2 + 2 * ys β M s ^ 2)).add
        (hX.const_mul 2)).add (iY2.const_mul 2)))
      have hm : Measurable fun G =>
          (xs r s + stepX b r G s.1 s.2.1) ^ 2 + (ys β M s + stepY β M r G s.1 s.2.1) ^ 2 :=
        ((measurable_const.add (stepX_meas b r s.1 s.2.1)).pow_const 2).add
          ((measurable_const.add (stepY_meas β M r s.1 s.2.1)).pow_const 2)
      refine h2.mono' hm.aestronglyMeasurable (ae_of_all _ fun G => ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (xs r s - stepX b r G s.1 s.2.1),
        sq_nonneg (ys β M s - stepY β M r G s.1 s.2.1)]
    · rw [eQ b]
      have hX := (iX2 b)
      have i00 : Integrable (fun G => 2 * xs r s ^ 2 + 2 * ys β M s ^ 2 +
          2 * stepX b r G s.1 s.2.1 ^ 2) (pastLaw ρ r) :=
        (integrable_const (2 * xs r s ^ 2 + 2 * ys β M s ^ 2)).add (hX.const_mul 2)
      have i0 : Integrable (fun G => 2 * xs r s ^ 2 + 2 * ys β M s ^ 2 +
          2 * stepX b r G s.1 s.2.1 ^ 2 + 2 * stepY β M r G s.1 s.2.1 ^ 2) (pastLaw ρ r) :=
        i00.add (iY2.const_mul 2)
      have hm : Measurable fun G =>
          (xs r s + stepX b r G s.1 s.2.1) ^ 2 + (ys β M s + stepY β M r G s.1 s.2.1) ^ 2 :=
        ((measurable_const.add (stepX_meas b r s.1 s.2.1)).pow_const 2).add
          ((measurable_const.add (stepY_meas β M r s.1 s.2.1)).pow_const 2)
      have iQ : Integrable (fun G => (xs r s + stepX b r G s.1 s.2.1) ^ 2 +
          (ys β M s + stepY β M r G s.1 s.2.1) ^ 2) (pastLaw ρ r) :=
        i0.mono' hm.aestronglyMeasurable (ae_of_all _ fun G => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          nlinarith [sq_nonneg (xs r s - stepX b r G s.1 s.2.1),
            sq_nonneg (ys β M s - stepY β M r G s.1 s.2.1)])
      have h := integral_mono iQ i0 fun G => by
        nlinarith [sq_nonneg (xs r s - stepX b r G s.1 s.2.1),
          sq_nonneg (ys β M s - stepY β M r G s.1 s.2.1)]
      rw [integral_add i00 (iY2.const_mul 2),
        integral_add (integrable_const _) (hX.const_mul 2), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_const_mul] at h
      have h4 := m4 b
      unfold Qs
      linarith
    · have h := hd.2
      rw [Fintype.sum_bool] at h
      rw [eP true, eP false, eg]
      unfold PhiS
      exact h

end Step

/-! ### Along the chain on one film -/

section Chain

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- Window j and the film after the cut j are independent: f ↦ (window j, film after the cut j)
carries ρ to pastLaw ρ r ⊗ ρ. -/
lemma win_split (hcρ : MarkedClocks α ρ frames flags) (r : Time) {N j : ℕ} (hj : j < N) :
    MeasurePreserving (fun f => (winsAt r N 0 f j, late (cutT r N 0 j) f)) ρ
      ((pastLaw ρ r).prod ρ) := by
  have e : (fun f => (winsAt r N 0 f j, late (cutT r N 0 j) f)) =
      separate r ∘ late (0 + tau r N j) := by
    funext f
    simp only [Function.comp_apply, separate, winsAt, excerpt]
    rw [late_add, cutT_eq r N 0 hj]
  rw [e]
  exact (split_film hcρ r).comp (late_mp hcρ _)

/-- A function of the state after j steps, read on the film after the cut j. -/
lemma st_comp (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) {N j : ℕ} (hj : j ≤ N)
    (φ : PState → ℝ) :
    (fun f => φ (pchain r A s₀ (winsAt r N 0 f) c j)) =
      (fun H => φ (pchain r A s₀ (gwin r j H) c j)) ∘ late (cutT r N 0 j) := by
  funext f
  simp only [Function.comp_apply]
  rw [chain_fac r A s₀ c N 0 f le_rfl hj]

lemma st_int (hcρ : MarkedClocks α ρ frames flags) (r : Time) (A : ℝ) (s₀ : PState)
    (c : ℕ → Bool) {N j : ℕ} (hj : j ≤ N) {φ : PState → ℝ} (hφ : Measurable φ) :
    Integrable (fun f => φ (pchain r A s₀ (winsAt r N 0 f) c j)) ρ ↔
      Integrable (fun H => φ (pchain r A s₀ (gwin r j H) c j)) ρ := by
  rw [st_comp r A s₀ c hj φ]
  exact (late_mp hcρ _).integrable_comp (hφ.comp (ych_meas r A s₀ c j j)).aestronglyMeasurable

lemma st_eq (hcρ : MarkedClocks α ρ frames flags) (r : Time) (A : ℝ) (s₀ : PState)
    (c : ℕ → Bool) {N j : ℕ} (hj : j ≤ N) {φ : PState → ℝ} (hφ : Measurable φ) :
    ∫ f, φ (pchain r A s₀ (winsAt r N 0 f) c j) ∂ρ =
      ∫ H, φ (pchain r A s₀ (gwin r j H) c j) ∂ρ := by
  rw [st_comp r A s₀ c hj φ]
  exact mp_integral (late_mp hcρ _) (hφ.comp (ych_meas r A s₀ c j j))

/-- A function of window j and the state after j steps, read on the product. -/
lemma wp_comp (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) {N j : ℕ} (hj : j ≤ N)
    (Ψ : Film × PState → ℝ) :
    (fun f => Ψ (winsAt r N 0 f j, pchain r A s₀ (winsAt r N 0 f) c j)) =
      (fun p : Film × Film => Ψ (p.1, pchain r A s₀ (gwin r j p.2) c j)) ∘
        (fun f => (winsAt r N 0 f j, late (cutT r N 0 j) f)) := by
  funext f
  simp only [Function.comp_apply]
  rw [chain_fac r A s₀ c N 0 f le_rfl hj]

lemma wp_meas (r : Time) (A : ℝ) (s₀ : PState) (c : ℕ → Bool) (j : ℕ)
    {Ψ : Film × PState → ℝ} (hΨ : Measurable Ψ) :
    Measurable fun p : Film × Film => Ψ (p.1, pchain r A s₀ (gwin r j p.2) c j) := by
  have h := hΨ.comp (measurable_fst.prodMk ((ych_meas r A s₀ c j j).comp measurable_snd))
  exact h

lemma wp_int (hcρ : MarkedClocks α ρ frames flags) (r : Time) (A : ℝ) (s₀ : PState)
    (c : ℕ → Bool) {N j : ℕ} (hj : j < N) {Ψ : Film × PState → ℝ} (hΨ : Measurable Ψ) :
    Integrable (fun f => Ψ (winsAt r N 0 f j, pchain r A s₀ (winsAt r N 0 f) c j)) ρ ↔
      Integrable (fun p : Film × Film => Ψ (p.1, pchain r A s₀ (gwin r j p.2) c j))
        ((pastLaw ρ r).prod ρ) := by
  rw [wp_comp r A s₀ c hj.le Ψ]
  exact (win_split hcρ r hj).integrable_comp (wp_meas r A s₀ c j hΨ).aestronglyMeasurable

lemma wp_eq (hcρ : MarkedClocks α ρ frames flags) (r : Time) (A : ℝ) (s₀ : PState)
    (c : ℕ → Bool) {N j : ℕ} (hj : j < N) {Ψ : Film × PState → ℝ} (hΨ : Measurable Ψ) :
    ∫ f, Ψ (winsAt r N 0 f j, pchain r A s₀ (winsAt r N 0 f) c j) ∂ρ =
      ∫ p, Ψ (p.1, pchain r A s₀ (gwin r j p.2) c j) ∂((pastLaw ρ r).prod ρ) := by
  rw [wp_comp r A s₀ c hj.le Ψ]
  exact mp_integral (win_split hcρ r hj) (wp_meas r A s₀ c j hΨ)

/-- Integrability on the product from integrable sections and an integrable bound on the
integrals of their norms. -/
lemma prod_int_of (r : Time) {Ψ : Film × Film → ℝ} (hΨ : Measurable Ψ) {B : Film → ℝ}
    (hB : Integrable B ρ) (hsec : ∀ H, Integrable (fun G => Ψ (G, H)) (pastLaw ρ r))
    (hbd : ∀ H, ∫ G, ‖Ψ (G, H)‖ ∂(pastLaw ρ r) ≤ B H) :
    Integrable Ψ ((pastLaw ρ r).prod ρ) := by
  rw [integrable_prod_iff' (μ := pastLaw ρ r) (ν := ρ) hΨ.aestronglyMeasurable]
  refine ⟨ae_of_all _ hsec, hB.mono' ?_ (ae_of_all _ fun H => ?_)⟩
  · exact (hΨ.norm.stronglyMeasurable.integral_prod_left' (μ := pastLaw ρ r)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hbd H

lemma Phi_abs_le (r : Time) (β M : ℝ) (s : PState) :
    |PhiS r β M s| ≤ 4 * (1 + Qs r β M s) := by
  have h := phi_growth (xs r s) (ys β M s)
  unfold PhiS Qs
  linarith

/-- The second moments along the chain are finite. -/
theorem ch_moments (hcρ : MarkedClocks α ρ frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp ρ r A β M C₃) (s₀ : PState) (c : ℕ → Bool) (N : ℕ) :
    ∀ j ≤ N, Integrable (fun f => Qs r β M (pchain r A s₀ (winsAt r N 0 f) c j)) ρ := by
  intro j
  induction j with
  | zero =>
    intro _
    show Integrable (fun _ => Qs r β M s₀) ρ
    exact integrable_const _
  | succ j ih =>
    intro hj
    have hjN : j < N := hj
    have IH := (st_int hcρ r A s₀ c hjN.le (Qs_meas r β M)).1 (ih hjN.le)
    have hΨ : Measurable fun p : Film × PState => Qs r β M (pstep r A (c j) p.1 p.2) :=
      (Qs_meas r β M).comp (pstep_meas r A (c j))
    have hP : Integrable (fun p : Film × Film =>
        Qs r β M (pstep r A (c j) p.1 (pchain r A s₀ (gwin r j p.2) c j)))
        ((pastLaw ρ r).prod ρ) := by
      have hB : Integrable (fun H => 2 * Qs r β M (pchain r A s₀ (gwin r j H) c j) +
          4 * (1 + C₃)) ρ := (IH.const_mul 2).add (integrable_const (4 * (1 + C₃)))
      refine prod_int_of (Ψ := fun p : Film × Film =>
        Qs r β M (pstep r A (c j) p.1 (pchain r A s₀ (gwin r j p.2) c j))) r
        (wp_meas r A s₀ c j hΨ) hB (fun H => ?_) (fun H => ?_)
      · exact (state_step hcρ hH (pchain r A s₀ (gwin r j H) c j)).2.1 (c j)
      · have h := (state_step hcρ hH (pchain r A s₀ (gwin r j H) c j)).2.2.1 (c j)
        have e : ∫ G, ‖Qs r β M (pstep r A (c j) G (pchain r A s₀ (gwin r j H) c j))‖
            ∂(pastLaw ρ r) = ∫ G, Qs r β M (pstep r A (c j) G
              (pchain r A s₀ (gwin r j H) c j)) ∂(pastLaw ρ r) :=
          integral_congr_ae (ae_of_all _ fun G => Real.norm_of_nonneg (Qs_nn r β M _))
        rw [e]
        exact h
    have h := (wp_int hcρ r A s₀ c hjN hΨ).2 hP
    exact h

/-- The drift at step j for one coin word (book with Fubini over the product of the window and the
film after the cut). -/
theorem ch_drift (hcρ : MarkedClocks α ρ frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp ρ r A β M C₃) (s₀ : PState) (c : ℕ → Bool) {N j : ℕ} (hj : j < N) :
    (∀ b : Bool, Integrable (fun f => PhiS r β M (pstep r A b (winsAt r N 0 f j)
      (pchain r A s₀ (winsAt r N 0 f) c j))) ρ) ∧
    Integrable (fun f => PhiS r β M (pchain r A s₀ (winsAt r N 0 f) c j)) ρ ∧
    Integrable (fun f => gd r A β M (pchain r A s₀ (winsAt r N 0 f) c j)) ρ ∧
    (∫ f, PhiS r β M (pstep r A true (winsAt r N 0 f j)
        (pchain r A s₀ (winsAt r N 0 f) c j)) ∂ρ +
      ∫ f, PhiS r β M (pstep r A false (winsAt r N 0 f j)
        (pchain r A s₀ (winsAt r N 0 f) c j)) ∂ρ) / 2 ≤
      ∫ f, PhiS r β M (pchain r A s₀ (winsAt r N 0 f) c j) ∂ρ -
        ∫ f, gd r A β M (pchain r A s₀ (winsAt r N 0 f) c j) ∂ρ := by
  have hr : 0 < (r:ℝ) := by linarith [hH.1]
  have hA := hH.2.1
  have IQ := ch_moments hcρ hH s₀ c N j hj.le
  have IQ' := (st_int hcρ r A s₀ c hj.le (Qs_meas r β M)).1 IQ
  -- Φ and gd of the state
  have iPK : Integrable (fun H => PhiS r β M (pchain r A s₀ (gwin r j H) c j)) ρ :=
    ((IQ'.const_mul 4).add (integrable_const 4)).mono'
      ((PhiS_meas r β M).comp (ych_meas r A s₀ c j j)).aestronglyMeasurable
      (ae_of_all _ fun H => by
        rw [Real.norm_eq_abs]
        have := Phi_abs_le r β M (pchain r A s₀ (gwin r j H) c j)
        show _ ≤ 4 * Qs r β M (pchain r A s₀ (gwin r j H) c j) + 4
        linarith)
  have igK : Integrable (fun H => gd r A β M (pchain r A s₀ (gwin r j H) c j)) ρ :=
    (integrable_const (1 / (4 * A))).mono'
      ((gd_meas r A β M).comp (ych_meas r A s₀ c j j)).aestronglyMeasurable
      (ae_of_all _ fun H => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gd_nn hr hA β M _)]
        exact gd_le hr hA β M _)
  -- the steps on the product
  have hΨ : ∀ b, Measurable fun p : Film × PState => PhiS r β M (pstep r A b p.1 p.2) :=
    fun b => (PhiS_meas r β M).comp (pstep_meas r A b)
  have hP : ∀ b, Integrable (fun p : Film × Film =>
      PhiS r β M (pstep r A b p.1 (pchain r A s₀ (gwin r j p.2) c j)))
      ((pastLaw ρ r).prod ρ) := by
    intro b
    have hB : Integrable (fun H => 4 + 4 * (4 * (1 + C₃)) +
        8 * Qs r β M (pchain r A s₀ (gwin r j H) c j)) ρ :=
      (integrable_const (4 + 4 * (4 * (1 + C₃)))).add (IQ'.const_mul 8)
    refine prod_int_of (Ψ := fun p : Film × Film =>
      PhiS r β M (pstep r A b p.1 (pchain r A s₀ (gwin r j p.2) c j))) r
      (wp_meas r A s₀ c j (hΨ b)) hB
      (fun H => (state_step hcρ hH (pchain r A s₀ (gwin r j H) c j)).1 b) (fun H => ?_)
    have hst := state_step hcρ hH (pchain r A s₀ (gwin r j H) c j)
    have iQb := hst.2.1 b
    have h1 : ∫ G, ‖PhiS r β M (pstep r A b G (pchain r A s₀ (gwin r j H) c j))‖
        ∂(pastLaw ρ r) ≤ ∫ G, 4 * (1 + Qs r β M (pstep r A b G
          (pchain r A s₀ (gwin r j H) c j))) ∂(pastLaw ρ r) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (((integrable_const 1).add iQb).const_mul 4)
        (ae_of_all _ fun G => by
          show ‖PhiS r β M (pstep r A b G (pchain r A s₀ (gwin r j H) c j))‖ ≤ _
          rw [Real.norm_eq_abs]; exact Phi_abs_le r β M _)
    rw [integral_const_mul, integral_add (integrable_const _) iQb, integral_const,
      probReal_univ, one_smul] at h1
    have h2 := hst.2.2.1 b
    show _ ≤ 4 + 4 * (4 * (1 + C₃)) + 8 * Qs r β M (pchain r A s₀ (gwin r j H) c j)
    linarith
  have hI : ∀ b, ∫ f, PhiS r β M (pstep r A b (winsAt r N 0 f j)
      (pchain r A s₀ (winsAt r N 0 f) c j)) ∂ρ =
      ∫ H, ∫ G, PhiS r β M (pstep r A b G (pchain r A s₀ (gwin r j H) c j))
        ∂(pastLaw ρ r) ∂ρ := by
    intro b
    have h := wp_eq hcρ r A s₀ c hj (hΨ b)
    rw [h, integral_prod_symm _ (hP b)]
  have iIb : ∀ b, Integrable (fun H => ∫ G, PhiS r β M (pstep r A b G
      (pchain r A s₀ (gwin r j H) c j)) ∂(pastLaw ρ r)) ρ := fun b =>
    (hP b).integral_prod_right
  refine ⟨fun b => (wp_int hcρ r A s₀ c hj (hΨ b)).2 (hP b),
    (st_int hcρ r A s₀ c hj.le (PhiS_meas r β M)).2 iPK,
    (st_int hcρ r A s₀ c hj.le (gd_meas r A β M)).2 igK, ?_⟩
  rw [hI true, hI false, ← integral_add (iIb true) (iIb false), ← integral_div,
    st_eq hcρ r A s₀ c hj.le (PhiS_meas r β M), st_eq hcρ r A s₀ c hj.le (gd_meas r A β M),
    ← integral_sub iPK igK]
  refine integral_mono (((iIb true).add (iIb false)).div_const 2) (iPK.sub igK) fun H => ?_
  exact (state_step hcρ hH _).2.2.2

end Chain

/-! ### The fair coin and the telescoping sum -/

section Coin

lemma coinAvg_mono (K : ℕ) {X Y : (ℕ → Bool) → ℝ} (h : ∀ c, X c ≤ Y c) :
    coinAvg K X ≤ coinAvg K Y := by
  unfold coinAvg
  exact div_le_div_of_nonneg_right (sum_le_sum fun w _ => h (cext w)) (by positivity)

lemma coinAvg_sub (K : ℕ) (X Y : (ℕ → Bool) → ℝ) :
    coinAvg K (fun c => X c - Y c) = coinAvg K X - coinAvg K Y := by
  unfold coinAvg
  rw [sum_sub_distrib, sub_div]

lemma coinAvg_add (K : ℕ) (X Y : (ℕ → Bool) → ℝ) :
    coinAvg K (fun c => X c + Y c) = coinAvg K X + coinAvg K Y := by
  unfold coinAvg
  rw [sum_add_distrib, add_div]

lemma coinAvg_const (K : ℕ) (a : ℝ) : coinAvg K (fun _ => a) = a := by
  unfold coinAvg
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp

lemma coinAvg_mul (K : ℕ) (a : ℝ) (X : (ℕ → Bool) → ℝ) :
    coinAvg K (fun c => a * X c) = a * coinAvg K X := by
  unfold coinAvg
  rw [← mul_sum, mul_div_assoc]

lemma coinAvg_nonneg (K : ℕ) {X : (ℕ → Bool) → ℝ} (h : ∀ c, 0 ≤ X c) : 0 ≤ coinAvg K X := by
  have := coinAvg_mono K h (Y := X) (X := fun _ => 0)
  rwa [coinAvg_const] at this

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- The coin step (book with the fair coin of step j): Ê Φ(z_{j+1}) ≤ Ê Φ(z_j) − Ê gd(z_j). -/
theorem coin_step (hcρ : MarkedClocks α ρ frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp ρ r A β M C₃) (s₀ : PState) {N j : ℕ} (hj : j < N) :
    coinAvg N (fun c => ∫ f, PhiS r β M (pchain r A s₀ (winsAt r N 0 f) c (j + 1)) ∂ρ) ≤
      coinAvg N (fun c => ∫ f, PhiS r β M (pchain r A s₀ (winsAt r N 0 f) c j) ∂ρ) -
        coinAvg N (fun c => ∫ f, gd r A β M (pchain r A s₀ (winsAt r N 0 f) c j) ∂ρ) := by
  have hHH : ∀ c c' : ℕ → Bool, (∀ i, i ≠ j → c i = c' i) →
      (fun b => ∫ f, PhiS r β M (pstep r A b (winsAt r N 0 f j)
        (pchain r A s₀ (winsAt r N 0 f) c j)) ∂ρ) =
      (fun b => ∫ f, PhiS r β M (pstep r A b (winsAt r N 0 f j)
        (pchain r A s₀ (winsAt r N 0 f) c' j)) ∂ρ) := by
    intro c c' hcc
    funext b
    congr 1
    funext f
    rw [pchain_coins r A s₀ (winsAt r N 0 f) fun i hi => hcc i (Nat.ne_of_lt hi)]
  have hfair := coin_fair hj (fun c b => ∫ f, PhiS r β M (pstep r A b (winsAt r N 0 f j)
    (pchain r A s₀ (winsAt r N 0 f) c j)) ∂ρ) hHH
  have e : (fun c => ∫ f, PhiS r β M (pchain r A s₀ (winsAt r N 0 f) c (j + 1)) ∂ρ) =
      fun c => ∫ f, PhiS r β M (pstep r A (c j) (winsAt r N 0 f j)
        (pchain r A s₀ (winsAt r N 0 f) c j)) ∂ρ := by
    funext c
    simp only [pchain_succ]
  rw [e, hfair, ← coinAvg_sub]
  exact coinAvg_mono N fun c => (ch_drift hcρ hH s₀ c hj).2.2.2

/-- The telescoping sum: Ê Φ(z_j) + Σ_{i<j} Ê gd(z_i) ≤ Φ(z_0) for j ≤ N. -/
theorem ch_tele (hcρ : MarkedClocks α ρ frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp ρ r A β M C₃) (s₀ : PState) (N : ℕ) :
    ∀ j ≤ N, coinAvg N (fun c => ∫ f, PhiS r β M (pchain r A s₀ (winsAt r N 0 f) c j) ∂ρ) +
      ∑ i ∈ range j,
        coinAvg N (fun c => ∫ f, gd r A β M (pchain r A s₀ (winsAt r N 0 f) c i) ∂ρ) ≤
      PhiS r β M s₀ := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [range_zero, sum_empty, add_zero]
    have e : (fun c : ℕ → Bool => ∫ f, PhiS r β M (pchain r A s₀ (winsAt r N 0 f) c 0) ∂ρ) =
        fun _ => PhiS r β M s₀ := by
      funext c
      show ∫ f, PhiS r β M s₀ ∂ρ = _
      rw [integral_const, probReal_univ, one_smul]
    rw [e, coinAvg_const]
  | succ j ih =>
    intro hj
    have h1 := ih (Nat.le_of_succ_le hj)
    have h2 := coin_step hcρ hH s₀ (Nat.lt_of_succ_le hj)
    rw [sum_range_succ]
    linarith

end Coin

end TetrominoDeposition.Cell.Edge
