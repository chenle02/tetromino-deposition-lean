/-
Le Chen. The edge, module 15: the chain of paired winners with the
separation on the scale α r; it freezes at separation A α r.
-/
module

public import TetrominoDeposition.Mix.Edge.Rewards
public import TetrominoDeposition.Cell.Edge.HalfPlaneChain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

variable {α : unitInterval} {P : Measure Film}

/-- The normalized separation x = (b − a)/r. -/
def xs (α : unitInterval) (r : Time) (s : PState) : ℝ := ((s.2.1 - s.1 : ℤ) : ℝ) / (α * r)

/-- Φ at the state. -/
def PhiS (α : unitInterval) (r : Time) (β M : ℝ) (s : PState) : ℝ := Phi (xs α r s) (ys β M s)

/-- |z|² = x² + y² at the state. -/
def Qs (α : unitInterval) (r : Time) (β M : ℝ) (s : PState) : ℝ := xs α r s ^ 2 + ys β M s ^ 2

open Classical in
/-- The drift weight x/(4|z|²) before stopping, zero once stopped. -/
def gd (α : unitInterval) (r : Time) (A β M : ℝ) (s : PState) : ℝ :=
  if s ∈ frozen r (A * α) then 0 else xs α r s / (4 * (xs α r s ^ 2 + ys β M s ^ 2))

lemma xs_meas (α : unitInterval) (r : Time) : Measurable (xs α r) := by
  have h := (measurable_of_countable fun z : ℤ × ℤ => (((z.2 - z.1 : ℤ) : ℝ)) / (α * r)).comp
    (measurable_fst.prodMk measurable_snd.fst : Measurable fun s : PState => (s.1, s.2.1))
  exact h

lemma PhiS_meas (α : unitInterval) (r : Time) (β M : ℝ) : Measurable (PhiS α r β M) := by
  have h := phi_meas.comp ((xs_meas α r).prodMk (ys_meas β M))
  exact h

lemma Qs_meas (α : unitInterval) (r : Time) (β M : ℝ) : Measurable (Qs α r β M) :=
  ((xs_meas α r).pow_const 2).add ((ys_meas β M).pow_const 2)

open Classical in
lemma gd_meas (α : unitInterval) (r : Time) (A β M : ℝ) : Measurable (gd α r A β M) := by
  unfold gd
  exact Measurable.ite (frozen_meas r (A * α)) measurable_const
    ((xs_meas α r).div ((((xs_meas α r).pow_const 2).add ((ys_meas β M).pow_const 2)).const_mul 4))

lemma Qs_nn (α : unitInterval) (r : Time) (β M : ℝ) (s : PState) : 0 ≤ Qs α r β M s := by
  unfold Qs; positivity

lemma act_of {r : Time} (hr : 0 < (α:ℝ) * r) {A : ℝ} (hA : 0 < A) {s : PState}
    (hf : s ∉ frozen r (A * α)) :
    A < xs α r s ∧ s.1 ≤ s.2.1 ∧ A * (α * r) ≤ |((s.2.1 - s.1 : ℤ) : ℝ)| := by
  have h : A * (α * r) < ((s.2.1 - s.1 : ℤ) : ℝ) := by
    have h' : ¬ (((s.2.1 - s.1 : ℤ) : ℝ) ≤ A * α * r) := hf
    rw [not_le, mul_assoc] at h'; exact h'
  refine ⟨?_, ?_, h.le.trans (le_abs_self _)⟩
  · unfold xs; rw [lt_div_iff₀ hr]; exact h
  · have h2 : (0:ℝ) < ((s.2.1 - s.1 : ℤ) : ℝ) := lt_of_le_of_lt (by positivity) h
    have h3 : (0:ℤ) < s.2.1 - s.1 := by exact_mod_cast h2
    omega

lemma gd_nn {r : Time} (hr : 0 < (α:ℝ) * r) {A : ℝ} (hA : 0 < A) (β M : ℝ) (s : PState) :
    0 ≤ gd α r A β M s := by
  unfold gd
  split_ifs with hf
  · exact le_rfl
  · have hx := (act_of hr hA hf).1
    have : 0 < xs α r s := hA.trans hx
    positivity

lemma gd_le {r : Time} (hr : 0 < (α:ℝ) * r) {A : ℝ} (hA : 0 < A) (β M : ℝ) (s : PState) :
    gd α r A β M s ≤ 1 / (4 * A) := by
  unfold gd
  split_ifs with hf
  · positivity
  · have hx := (act_of hr hA hf).1
    have hx0 : 0 < xs α r s := hA.trans hx
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (ys β M s)]

lemma pmove_xs (α : unitInterval) (r : Time) (b : Bool) (G : Film) (s : PState) :
    xs α r (pmove r b G s) = xs α r s + stepX α b r G s.1 s.2.1 := by
  simp only [xs, pmove, stepX, dpos]
  push_cast
  ring

lemma pmove_ys (r : Time) (β M : ℝ) (b : Bool) (G : Film) (s : PState) :
    ys β M (pmove r b G s) = ys β M s + stepY β M r G s.1 s.2.1 := by
  simp only [ys, pmove, stepY]
  ring

/-- The hypotheses of the chain on the scale α r: A ≥ 3200 C₃, and the martingale pair at every
two sites at distance at least A α r. -/
def ChainHyp (α : unitInterval) (P : Measure Film) (r : Time) (A β M C₃ : ℝ) : Prop :=
  1 ≤ (α:ℝ) * r ∧ 0 < A ∧ 3200 * C₃ ≤ A ∧ 0 ≤ C₃ ∧
    ∀ a b : ℤ, A * (α * r) ≤ |((b - a : ℤ) : ℝ)| → MartAt α P r β M C₃ a b

lemma Phi_abs_le (α : unitInterval) (r : Time) (β M : ℝ) (s : PState) :
    |PhiS α r β M s| ≤ 4 * (1 + Qs α r β M s) := by
  have h := phi_growth (xs α r s) (ys β M s)
  unfold PhiS Qs
  linarith

variable [IsProbabilityMeasure P]

/-- One state: the steps of both tie rules are integrable in Φ and |z|², |z|² grows by at most
4(1 + C₃) on average, and the coin-averaged step lowers Φ by gd. -/
theorem state_step (hcP : MarkedClocks α P frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp α P r A β M C₃) (s : PState) :
    (∀ b : Bool, Integrable (fun G => PhiS α r β M (pstep r (A * α) b G s)) (pastLaw P r)) ∧
    (∀ b : Bool, Integrable (fun G => Qs α r β M (pstep r (A * α) b G s)) (pastLaw P r)) ∧
    (∀ b : Bool, ∫ G, Qs α r β M (pstep r (A * α) b G s) ∂(pastLaw P r) ≤
      2 * Qs α r β M s + 4 * (1 + C₃)) ∧
    (∫ G, PhiS α r β M (pstep r (A * α) true G s) ∂(pastLaw P r) +
      ∫ G, PhiS α r β M (pstep r (A * α) false G s) ∂(pastLaw P r)) / 2 ≤
      PhiS α r β M s - gd α r A β M s := by
  classical
  obtain ⟨h1, hA, hbig, hC, hmart⟩ := hH
  have hr : 0 < (α:ℝ) * r := by linarith
  by_cases hf : s ∈ frozen r (A * α)
  · have e : ∀ b G, pstep r (A * α) b G s = s := fun b G => by simp [pstep, hf]
    have eg : gd α r A β M s = 0 := by simp [gd, hf]
    simp only [e, eg, integral_const, probReal_univ, one_smul, sub_zero]
    refine ⟨fun _ => integrable_const _, fun _ => integrable_const _, fun _ => ?_, by ring_nf; rfl⟩
    have := Qs_nn α r β M s
    linarith
  · obtain ⟨hx, hab, hAr⟩ := act_of hr hA hf
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hmart s.1 s.2.1 hAr
    have e : ∀ b G, pstep r (A * α) b G s = pmove r b G s := fun b G => by simp [pstep, hf]
    have eg : gd α r A β M s = xs α r s / (4 * (xs α r s ^ 2 + ys β M s ^ 2)) := by simp [gd, hf]
    have eP : ∀ b, (fun G => PhiS α r β M (pstep r (A * α) b G s)) = fun G =>
        Phi (xs α r s + stepX α b r G s.1 s.2.1) (ys β M s + stepY β M r G s.1 s.2.1) := by
      intro b; funext G; rw [e, PhiS, pmove_xs, pmove_ys]
    have eQ : ∀ b, (fun G => Qs α r β M (pstep r (A * α) b G s)) = fun G =>
        (xs α r s + stepX α b r G s.1 s.2.1) ^ 2 + (ys β M s + stepY β M r G s.1 s.2.1) ^ 2 := by
      intro b; funext G; rw [e, Qs, pmove_xs, pmove_ys]
    have hx0 : 0 < xs α r s := hA.trans hx
    have hd := drift_abstract (μ := pastLaw P r) (fun c => stepX_meas α c r s.1 s.2.1)
      (stepY_meas β M r s.1 s.2.1) (y := ys β M s) hx0 (hbig.trans hx.le) m1 m2 m3 m4 m5 m6
      (fun c => step_order hcP c hr hab)
    -- second moments
    have iX2 : ∀ b, Integrable (fun G => stepX α b r G s.1 s.2.1 ^ 2) (pastLaw P r) := fun b =>
      (m6 b 2 (by norm_num)).1.congr (ae_of_all _ fun G => sq_abs _)
    have iY2 : Integrable (fun G => stepY β M r G s.1 s.2.1 ^ 2) (pastLaw P r) :=
      (m6 true 2 (by norm_num)).2.congr (ae_of_all _ fun G => sq_abs _)
    have iY3 : Integrable (fun G => |stepY β M r G s.1 s.2.1| ^ 3) (pastLaw P r) :=
      (m6 true 3 le_rfl).2
    have hY2 : ∫ G, stepY β M r G s.1 s.2.1 ^ 2 ∂(pastLaw P r) ≤ 1 + C₃ := by
      have i1 : Integrable (fun G => (1:ℝ) + |stepY β M r G s.1 s.2.1| ^ 3) (pastLaw P r) :=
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
      have h2 := ((((integrable_const (2 * xs α r s ^ 2 + 2 * ys β M s ^ 2)).add
        (hX.const_mul 2)).add (iY2.const_mul 2)))
      have hm : Measurable fun G =>
          (xs α r s + stepX α b r G s.1 s.2.1) ^ 2 + (ys β M s + stepY β M r G s.1 s.2.1) ^ 2 :=
        ((measurable_const.add (stepX_meas α b r s.1 s.2.1)).pow_const 2).add
          ((measurable_const.add (stepY_meas β M r s.1 s.2.1)).pow_const 2)
      refine h2.mono' hm.aestronglyMeasurable (ae_of_all _ fun G => ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (xs α r s - stepX α b r G s.1 s.2.1),
        sq_nonneg (ys β M s - stepY β M r G s.1 s.2.1)]
    · rw [eQ b]
      have hX := (iX2 b)
      have i00 : Integrable (fun G => 2 * xs α r s ^ 2 + 2 * ys β M s ^ 2 +
          2 * stepX α b r G s.1 s.2.1 ^ 2) (pastLaw P r) :=
        (integrable_const (2 * xs α r s ^ 2 + 2 * ys β M s ^ 2)).add (hX.const_mul 2)
      have i0 : Integrable (fun G => 2 * xs α r s ^ 2 + 2 * ys β M s ^ 2 +
          2 * stepX α b r G s.1 s.2.1 ^ 2 + 2 * stepY β M r G s.1 s.2.1 ^ 2) (pastLaw P r) :=
        i00.add (iY2.const_mul 2)
      have hm : Measurable fun G =>
          (xs α r s + stepX α b r G s.1 s.2.1) ^ 2 + (ys β M s + stepY β M r G s.1 s.2.1) ^ 2 :=
        ((measurable_const.add (stepX_meas α b r s.1 s.2.1)).pow_const 2).add
          ((measurable_const.add (stepY_meas β M r s.1 s.2.1)).pow_const 2)
      have iQ : Integrable (fun G => (xs α r s + stepX α b r G s.1 s.2.1) ^ 2 +
          (ys β M s + stepY β M r G s.1 s.2.1) ^ 2) (pastLaw P r) :=
        i0.mono' hm.aestronglyMeasurable (ae_of_all _ fun G => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          nlinarith [sq_nonneg (xs α r s - stepX α b r G s.1 s.2.1),
            sq_nonneg (ys β M s - stepY β M r G s.1 s.2.1)])
      have h := integral_mono iQ i0 fun G => by
        nlinarith [sq_nonneg (xs α r s - stepX α b r G s.1 s.2.1),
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

/-- The second moments along the chain are finite. -/
theorem ch_moments (hcP : MarkedClocks α P frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp α P r A β M C₃) (s₀ : PState) (c : ℕ → Bool) (N : ℕ) :
    ∀ j ≤ N, Integrable (fun f => Qs α r β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j)) P := by
  intro j
  induction j with
  | zero =>
    intro _
    show Integrable (fun _ => Qs α r β M s₀) P
    exact integrable_const _
  | succ j ih =>
    intro hj
    have hjN : j < N := hj
    have IH := (st_int hcP r (A * α) s₀ c hjN.le (Qs_meas α r β M)).1 (ih hjN.le)
    have hΨ : Measurable fun p : Film × PState => Qs α r β M (pstep r (A * α) (c j) p.1 p.2) :=
      (Qs_meas α r β M).comp (pstep_meas r (A * α) (c j))
    have hP : Integrable (fun p : Film × Film =>
        Qs α r β M (pstep r (A * α) (c j) p.1 (pchain r (A * α) s₀ (gwin r j p.2) c j)))
        ((pastLaw P r).prod P) := by
      have hB : Integrable (fun H => 2 * Qs α r β M (pchain r (A * α) s₀ (gwin r j H) c j) +
          4 * (1 + C₃)) P := (IH.const_mul 2).add (integrable_const (4 * (1 + C₃)))
      refine prod_int_of (Ψ := fun p : Film × Film =>
        Qs α r β M (pstep r (A * α) (c j) p.1 (pchain r (A * α) s₀ (gwin r j p.2) c j))) r
        (wp_meas r (A * α) s₀ c j hΨ) hB (fun H => ?_) (fun H => ?_)
      · exact (state_step hcP hH (pchain r (A * α) s₀ (gwin r j H) c j)).2.1 (c j)
      · have h := (state_step hcP hH (pchain r (A * α) s₀ (gwin r j H) c j)).2.2.1 (c j)
        have e : ∫ G, ‖Qs α r β M (pstep r (A * α) (c j) G (pchain r (A * α) s₀ (gwin r j H) c j))‖
            ∂(pastLaw P r) = ∫ G, Qs α r β M (pstep r (A * α) (c j) G
              (pchain r (A * α) s₀ (gwin r j H) c j)) ∂(pastLaw P r) :=
          integral_congr_ae (ae_of_all _ fun G => Real.norm_of_nonneg (Qs_nn α r β M _))
        rw [e]
        exact h
    have h := (wp_int hcP r (A * α) s₀ c hjN hΨ).2 hP
    exact h

/-- The drift at step j for one coin word (book with Fubini over the product of the window and the
film after the cut). -/
theorem ch_drift (hcP : MarkedClocks α P frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp α P r A β M C₃) (s₀ : PState) (c : ℕ → Bool) {N j : ℕ} (hj : j < N) :
    (∀ b : Bool, Integrable (fun f => PhiS α r β M (pstep r (A * α) b (winsAt r N 0 f j)
      (pchain r (A * α) s₀ (winsAt r N 0 f) c j))) P) ∧
    Integrable (fun f => PhiS α r β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j)) P ∧
    Integrable (fun f => gd α r A β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j)) P ∧
    (∫ f, PhiS α r β M (pstep r (A * α) true (winsAt r N 0 f j)
        (pchain r (A * α) s₀ (winsAt r N 0 f) c j)) ∂P +
      ∫ f, PhiS α r β M (pstep r (A * α) false (winsAt r N 0 f j)
        (pchain r (A * α) s₀ (winsAt r N 0 f) c j)) ∂P) / 2 ≤
      ∫ f, PhiS α r β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j) ∂P -
        ∫ f, gd α r A β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j) ∂P := by
  have hr : 0 < (α:ℝ) * r := by linarith [hH.1]
  have hA := hH.2.1
  have IQ := ch_moments hcP hH s₀ c N j hj.le
  have IQ' := (st_int hcP r (A * α) s₀ c hj.le (Qs_meas α r β M)).1 IQ
  -- Φ and gd of the state
  have iPK : Integrable (fun H => PhiS α r β M (pchain r (A * α) s₀ (gwin r j H) c j)) P :=
    ((IQ'.const_mul 4).add (integrable_const 4)).mono'
      ((PhiS_meas α r β M).comp (ych_meas r (A * α) s₀ c j j)).aestronglyMeasurable
      (ae_of_all _ fun H => by
        rw [Real.norm_eq_abs]
        have := Phi_abs_le α r β M (pchain r (A * α) s₀ (gwin r j H) c j)
        show _ ≤ 4 * Qs α r β M (pchain r (A * α) s₀ (gwin r j H) c j) + 4
        linarith)
  have igK : Integrable (fun H => gd α r A β M (pchain r (A * α) s₀ (gwin r j H) c j)) P :=
    (integrable_const (1 / (4 * A))).mono'
      ((gd_meas α r A β M).comp (ych_meas r (A * α) s₀ c j j)).aestronglyMeasurable
      (ae_of_all _ fun H => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gd_nn hr hA β M _)]
        exact gd_le hr hA β M _)
  -- the steps on the product
  have hΨ : ∀ b, Measurable fun p : Film × PState => PhiS α r β M (pstep r (A * α) b p.1 p.2) :=
    fun b => (PhiS_meas α r β M).comp (pstep_meas r (A * α) b)
  have hP : ∀ b, Integrable (fun p : Film × Film =>
      PhiS α r β M (pstep r (A * α) b p.1 (pchain r (A * α) s₀ (gwin r j p.2) c j)))
      ((pastLaw P r).prod P) := by
    intro b
    have hB : Integrable (fun H => 4 + 4 * (4 * (1 + C₃)) +
        8 * Qs α r β M (pchain r (A * α) s₀ (gwin r j H) c j)) P :=
      (integrable_const (4 + 4 * (4 * (1 + C₃)))).add (IQ'.const_mul 8)
    refine prod_int_of (Ψ := fun p : Film × Film =>
      PhiS α r β M (pstep r (A * α) b p.1 (pchain r (A * α) s₀ (gwin r j p.2) c j))) r
      (wp_meas r (A * α) s₀ c j (hΨ b)) hB
      (fun H => (state_step hcP hH (pchain r (A * α) s₀ (gwin r j H) c j)).1 b) (fun H => ?_)
    have hst := state_step hcP hH (pchain r (A * α) s₀ (gwin r j H) c j)
    have iQb := hst.2.1 b
    have h1 : ∫ G, ‖PhiS α r β M (pstep r (A * α) b G (pchain r (A * α) s₀ (gwin r j H) c j))‖
        ∂(pastLaw P r) ≤ ∫ G, 4 * (1 + Qs α r β M (pstep r (A * α) b G
          (pchain r (A * α) s₀ (gwin r j H) c j))) ∂(pastLaw P r) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (((integrable_const 1).add iQb).const_mul 4)
        (ae_of_all _ fun G => by
          show ‖PhiS α r β M (pstep r (A * α) b G (pchain r (A * α) s₀ (gwin r j H) c j))‖ ≤ _
          rw [Real.norm_eq_abs]; exact Phi_abs_le α r β M _)
    rw [integral_const_mul, integral_add (integrable_const _) iQb, integral_const,
      probReal_univ, one_smul] at h1
    have h2 := hst.2.2.1 b
    show _ ≤ 4 + 4 * (4 * (1 + C₃)) + 8 * Qs α r β M (pchain r (A * α) s₀ (gwin r j H) c j)
    linarith
  have hI : ∀ b, ∫ f, PhiS α r β M (pstep r (A * α) b (winsAt r N 0 f j)
      (pchain r (A * α) s₀ (winsAt r N 0 f) c j)) ∂P =
      ∫ H, ∫ G, PhiS α r β M (pstep r (A * α) b G (pchain r (A * α) s₀ (gwin r j H) c j))
        ∂(pastLaw P r) ∂P := by
    intro b
    have h := wp_eq hcP r (A * α) s₀ c hj (hΨ b)
    rw [h, integral_prod_symm _ (hP b)]
  have iIb : ∀ b, Integrable (fun H => ∫ G, PhiS α r β M (pstep r (A * α) b G
      (pchain r (A * α) s₀ (gwin r j H) c j)) ∂(pastLaw P r)) P := fun b =>
    (hP b).integral_prod_right
  refine ⟨fun b => (wp_int hcP r (A * α) s₀ c hj (hΨ b)).2 (hP b),
    (st_int hcP r (A * α) s₀ c hj.le (PhiS_meas α r β M)).2 iPK,
    (st_int hcP r (A * α) s₀ c hj.le (gd_meas α r A β M)).2 igK, ?_⟩
  rw [hI true, hI false, ← integral_add (iIb true) (iIb false), ← integral_div,
    st_eq hcP r (A * α) s₀ c hj.le (PhiS_meas α r β M), st_eq hcP r (A * α) s₀ c hj.le
        (gd_meas α r A β M),
    ← integral_sub iPK igK]
  refine integral_mono (((iIb true).add (iIb false)).div_const 2) (iPK.sub igK) fun H => ?_
  exact (state_step hcP hH _).2.2.2

/-- The coin step (book with the fair coin of step j): Ê Φ(z_{j+1}) ≤ Ê Φ(z_j) − Ê gd(z_j). -/
theorem coin_step (hcP : MarkedClocks α P frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp α P r A β M C₃) (s₀ : PState) {N j : ℕ} (hj : j < N) :
    coinAvg N (fun c => ∫ f, PhiS α r β M (pchain r (A * α) s₀ (winsAt r N 0 f) c (j + 1)) ∂P) ≤
      coinAvg N (fun c => ∫ f, PhiS α r β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j) ∂P) -
        coinAvg N (fun c => ∫ f, gd α r A β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j) ∂P) := by
  have hHH : ∀ c c' : ℕ → Bool, (∀ i, i ≠ j → c i = c' i) →
      (fun b => ∫ f, PhiS α r β M (pstep r (A * α) b (winsAt r N 0 f j)
        (pchain r (A * α) s₀ (winsAt r N 0 f) c j)) ∂P) =
      (fun b => ∫ f, PhiS α r β M (pstep r (A * α) b (winsAt r N 0 f j)
        (pchain r (A * α) s₀ (winsAt r N 0 f) c' j)) ∂P) := by
    intro c c' hcc
    funext b
    congr 1
    funext f
    rw [pchain_coins r (A * α) s₀ (winsAt r N 0 f) fun i hi => hcc i (Nat.ne_of_lt hi)]
  have hfair := coin_fair hj (fun c b => ∫ f, PhiS α r β M (pstep r (A * α) b (winsAt r N 0 f j)
    (pchain r (A * α) s₀ (winsAt r N 0 f) c j)) ∂P) hHH
  have e : (fun c => ∫ f, PhiS α r β M (pchain r (A * α) s₀ (winsAt r N 0 f) c (j + 1)) ∂P) =
      fun c => ∫ f, PhiS α r β M (pstep r (A * α) (c j) (winsAt r N 0 f j)
        (pchain r (A * α) s₀ (winsAt r N 0 f) c j)) ∂P := by
    funext c
    simp only [pchain_succ]
  rw [e, hfair, ← coinAvg_sub]
  exact coinAvg_mono N fun c => (ch_drift hcP hH s₀ c hj).2.2.2

/-- The telescoping sum: Ê Φ(z_j) + Σ_{i<j} Ê gd(z_i) ≤ Φ(z_0) for j ≤ N. -/
theorem ch_tele (hcP : MarkedClocks α P frames flags) {r : Time} {A β M C₃ : ℝ}
    (hH : ChainHyp α P r A β M C₃) (s₀ : PState) (N : ℕ) :
    ∀ j ≤ N, coinAvg N (fun c => ∫ f, PhiS α r β M (pchain r (A * α) s₀ (winsAt r N 0 f) c j) ∂P) +
      ∑ i ∈ range j,
        coinAvg N (fun c => ∫ f, gd α r A β M (pchain r (A * α) s₀ (winsAt r N 0 f) c i) ∂P) ≤
      PhiS α r β M s₀ := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [range_zero, sum_empty, add_zero]
    have e : (fun c : ℕ → Bool => ∫ f, PhiS α r β M (pchain r (A * α) s₀ (winsAt r N 0 f) c 0) ∂P) =
        fun _ => PhiS α r β M s₀ := by
      funext c
      show ∫ f, PhiS α r β M s₀ ∂P = _
      rw [integral_const, probReal_univ, one_smul]
    rw [e, coinAvg_const]
  | succ j ih =>
    intro hj
    have h1 := ih (Nat.le_of_succ_le hj)
    have h2 := coin_step hcP hH s₀ (Nat.lt_of_succ_le hj)
    rw [sum_range_succ]
    linarith

end TetrominoDeposition.Mix.Edge
