/-
Le Chen. The centred moment comparison. The argument is that of
Cell.ReadComparison, restricted to the readouts of ScoreGain.
As in the passage-time arguments of D. J. Aldous, Weak Concentration for First Passage
Percolation Times on Graphs and General Increasing Set-valued Processes (2016), and T. Sudijono,
A Linear Variance Bound for Ballistic Deposition (2026), we bound the jumps of a conditional
mean. As we reveal more clock rings, less time remains until the fixed end time.
-/
module

public import TetrominoDeposition.Mix.ScoreGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell

section Machine

variable {α : unitInterval} {u : ℝ} {A : Finset ℤ} {F : Profile ℝ → ℝ}
  {d : (Profile ℝ → ℝ) → ℝ → ℝ} {b : (Profile ℝ → ℝ) → ℝ} {s t T ε : ℝ} {n : ℕ}

/-- `Cell.ReadComparison` for the smaller class of readouts. -/
structure RaiseComparison (α : unitInterval) (u : ℝ)
    (d : (Profile ℝ → ℝ) → ℝ → ℝ) (b : (Profile ℝ → ℝ) → ℝ) : Prop where
  initial : ∀ {A F}, RaiseRead A F → d F 0 ≤ 0
  step : ∀ {A F}, RaiseRead A F → ∀ p, b (F ∘ siteLaunch u p) ≤ b F + 1
  upper : ∀ T : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {A F}, RaiseRead A F → ∀ t, 0 ≤ t → t ≤ T →
    d F t ≤ A.card * C * Real.exp (b F)
  slope : ∀ {A F}, RaiseRead A F → ContinuousOn (d F) (Ici 0) ∧
    ∃ f' : ℝ → ℝ, ∀ t, 0 ≤ t → HasDerivWithinAt (d F) (f' t) (Ici t) t ∧
      f' t ≤ localGenerator α u A (fun G => d G t) F

def raiseFence (d : (Profile ℝ → ℝ) → ℝ → ℝ) (b : (Profile ℝ → ℝ) → ℝ)
    (ε s T : ℝ) (n : ℕ) :=
  ∀ {A F}, RaiseRead A F → A.card ≤ 2 * (n + 1) → ∀ t ∈ Icc s T,
    d F t ≤ fence ε (b F) ((n : ℝ) + 1) s t

lemma RaiseComparison.contact (h : RaiseComparison α u d b)
    (he : 0 < ε) (hw : (T - s) * supportRate ≤ 1)
    (ih : raiseFence d b ε s T (n + 1)) (hf : RaiseRead A F)
    (hk : A.card ≤ 2 * (n + 1)) (ht : t ∈ Ico s T)
    (eq : d F t = fence ε (b F) ((n : ℝ) + 1) s t) :
    localGenerator α u A (fun G => d G t) F <
      supportRate * ((n : ℝ) + 1) * fence ε (b F) ((n : ℝ) + 1) s t := by
  have hp := fence_pos he (show 0 < (n : ℝ) + 1 by positivity) (b F) s t
  have hk' : (A.card : ℝ) ≤ 2 * ((n : ℝ) + 1) := by exact_mod_cast hk
  refine lt_of_le_of_lt (generator_le α ?_) (fence_strict hp (by positivity) hk')
  intro p _
  have hh := ih (hf.after u p) (by have := neighbours_card A p; omega) t ⟨ht.1, ht.2.le⟩
  rw [Nat.cast_succ] at hh
  refine (sub_le_self _ (eq.symm ▸ hp.le : 0 ≤ d F t)).trans (hh.trans ?_)
  refine fence_step he (by simp) (h.step hf p) ?_
  exact (mul_le_mul_of_nonneg_right (show t - s ≤ T - s from by gcongr; exact ht.2.le)
    supportRate_pos.le).trans hw

lemma RaiseComparison.descend (h : RaiseComparison α u d b)
    (he : 0 < ε) (hs : 0 ≤ s) (hw : (T - s) * supportRate ≤ 1)
    (hi : ∀ {A F}, RaiseRead A F → d F s ≤ 0)
    (ih : raiseFence d b ε s T (n + 1)) : raiseFence d b ε s T n := by
  intro A F hf hk
  obtain ⟨hc, f', hd⟩ := h.slope hf
  have h₀ := (hi hf).trans (fence_pos he (show 0 < (n : ℝ) + 1 by positivity) (b F) s s).le
  intro t ht
  refine image_le_of_deriv_right_lt_deriv_boundary (f' := f')
    (hc.mono (show Icc s T ⊆ Ici 0 from fun _ hx => hs.trans hx.1))
    (fun x hx => (hd x (hs.trans hx.1)).1) h₀ (fence_deriv _ _ _ _) ?_ ht
  intro x hx eq
  exact lt_of_le_of_lt (hd x (hs.trans hx.1)).2 (h.contact he hw ih hf hk hx eq)

lemma RaiseComparison.bound (h : RaiseComparison α u d b)
    (he : 0 < ε) (hs : 0 ≤ s) (hw : (T - s) * supportRate ≤ 1)
    (hi : ∀ {A F}, RaiseRead A F → d F s ≤ 0)
    (n : ℕ) : raiseFence d b ε s T n := by
  obtain ⟨C, hc, hb⟩ := h.upper T
  obtain ⟨l, hl⟩ := exists_nat_gt (2 * C / ε)
  let m := max n l
  intro A₀ F₀ hf₀ hk₀
  refine Nat.decreasingInduction (n := m) (motive := fun k _ => raiseFence d b ε s T k)
    (fun _ _ => h.descend he hs hw hi) ?_ (le_max_left n l) hf₀ hk₀
  intro A F hf hk t ht
  refine (hb hf t (hs.trans ht.1) ht.2).trans
    (fence_large he (by simp) hc (by exact_mod_cast hk) ?_ _ ht.1)
  have hl' : (l : ℝ) ≤ m := by exact_mod_cast le_max_right n l
  exact ((div_lt_iff₀ he).mp hl).le.trans (mul_le_mul_of_nonneg_right (by linarith) he.le)

lemma RaiseComparison.window (h : RaiseComparison α u d b)
    (hs : 0 ≤ s) (hst : s ≤ t) (hw : (t - s) * supportRate ≤ 1)
    (hi : ∀ {A F}, RaiseRead A F → d F s ≤ 0)
    (hf : RaiseRead A F) : d F t ≤ 0 := by
  let n := (A.card : ℝ) + 1
  have hp := fence_pos zero_lt_one (show 0 < n by unfold n; positivity) (b F) s t
  refine le_of_forall_pos_le_add fun ε he => ?_
  have hb := h.bound (div_pos he hp) hs hw hi A.card hf (by omega) t ⟨hst, le_rfl⟩
  refine hb.trans (le_of_eq ?_)
  rw [zero_add]
  change fence (ε / fence 1 (b F) n s t) (b F) n s t = ε
  rw [show ∀ k, fence k (b F) n s t = k * fence 1 (b F) n s t by
    intro k; unfold fence; ring]
  exact div_mul_cancel₀ _ hp.ne'

lemma RaiseComparison.nonpos (h : RaiseComparison α u d b)
    (hf : RaiseRead A F) (ht : 0 ≤ t) : d F t ≤ 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t * supportRate)
  have hr := supportRate_pos
  suffices ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t * supportRate ≤ n →
      ∀ {A F}, RaiseRead A F → d F t ≤ 0 from this n t ht hn.le hf
  intro m
  induction m with
  | zero =>
    intro x hx hle A F hf
    rw [Nat.cast_zero] at hle
    have he : x = 0 := le_antisymm (nonpos_of_mul_nonpos_left hle hr) hx
    rw [he]
    exact h.initial hf
  | succ m ih =>
    intro x hx hle A F hf
    rw [Nat.cast_succ] at hle
    by_cases he : x * supportRate ≤ m
    · exact ih x hx he hf
    have h₀ : 0 ≤ (m : ℝ) / supportRate := by positivity
    have h₁ := (div_le_iff₀ hr).mpr (le_of_not_ge he)
    have heq := div_mul_cancel₀ (m : ℝ) hr.ne'
    exact h.window h₀ h₁ (by rw [sub_mul, heq]; linarith)
      (fun hg => ih _ h₀ heq.le hg) hf

end Machine

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ a k t : ℝ}

/-- The exponential gains against the slope of the mean. The S launches are centred by
their least total rate 1-α, and this is where the sum of their gains is used. -/
lemma gain_exp (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (hf : RaiseRead A F)
    (hu : √(α : ℝ) * |u| ≤ U) (hU : 0 ≤ U)
    (hθ : |θ| * (stickyGain U / √(α : ℝ)) ≤ 1 / 2) (x : ℝ) :
    let K := stickyGain U / √(α : ℝ)
    ∑ p ∈ tags A, (intensity α p.2 : ℝ) * (Real.exp (θ * gain P N B u F x p) - 1) ≤
      θ * (1 + K * θ) * localGenerator α u A (fun G => readMean P N B u G x) F -
        (θ ^ 2 * K * (1 - α) - θ ^ 2) := by
  intro K
  have hd := Real.sqrt_pos.mpr hα
  have hd1 : √(α : ℝ) ≤ 1 := Real.sqrt_le_one.mpr α.2.2
  have hD : 1 ≤ stickyGain U := by unfold stickyGain; linarith [Real.exp_pos 1]
  have hK : 1 ≤ K := (one_le_div hd).mpr (hd1.trans hD)
  have hθ1 : |θ| * 1 ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hK (abs_nonneg θ)).trans hθ
  have hq : 0 ≤ θ ^ 2 * (K - 1) := mul_nonneg (sq_nonneg θ) (by linarith)
  have hs (p : Tag) : Real.exp (θ * gain P N B u F x p) - 1 ≤
      θ * (1 + K * θ) * gain P N B u F x p -
        if p.2 then 0 else θ ^ 2 * (K - 1) * gain P N B u F x p := by
    have h₀ := gain_nonneg h hα hf.read u x p
    obtain ⟨i, e⟩ := p
    cases e
    · have := launch_exp_gain (x := 0) h₀ (gain_vertical h hf.read u x i) hθ1
      simp only [zero_add, mul_zero, Real.exp_zero, one_mul] at this
      simp only [Bool.false_eq_true, ite_false]
      linarith
    · have := launch_exp_gain (x := 0) h₀ (gain_sticky h hα hf.read hu x (i, true)) hθ
      simp only [zero_add, mul_zero, Real.exp_zero, one_mul] at this
      simp only [ite_true]
      linarith
  refine (Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (hs p) (intensity α p.2).coe_nonneg).trans ?_
  have e₁ : ∑ p ∈ tags A, (intensity α p.2 : ℝ) * (θ * (1 + K * θ) * gain P N B u F x p -
      if p.2 then 0 else θ ^ 2 * (K - 1) * gain P N B u F x p) =
      θ * (1 + K * θ) * localGenerator α u A (fun G => readMean P N B u G x) F -
        ∑ p ∈ tags A, (intensity α p.2 : ℝ) *
          if p.2 then 0 else θ ^ 2 * (K - 1) * gain P N B u F x p := by
    rw [generator_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e₂ : ∑ p ∈ tags A, (intensity α p.2 : ℝ) *
      (if p.2 then 0 else θ ^ 2 * (K - 1) * gain P N B u F x p) =
      θ ^ 2 * (K - 1) * (1 - α) * ∑ i ∈ A, gain P N B u F x (i, false) := by
    rw [tags, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, (intensity_values α).2]
    ring
  rw [e₁, e₂]
  have h₁ := mul_le_mul_of_nonneg_left (gain_sum h hf u x)
    (mul_nonneg hq (sub_nonneg.mpr α.2.2))
  have h₂ := mul_nonneg (sq_nonneg θ) hα.le
  linarith

/-- The error against the exponential of the mean at the changed age, centred at rate k. -/
def raiseError (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (u θ a k : ℝ)
    (F : Profile ℝ → ℝ) (t : ℝ) :=
  readMean P N B u (expRead θ F) t - Real.exp (θ * readMean P N B u F (a * t) - k * t)

lemma raise_slope (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (hf : RaiseRead A F)
    (hu : √(α : ℝ) * |u| ≤ U) (hU : 0 ≤ U)
    (hθ : |θ| * (stickyGain U / √(α : ℝ)) ≤ 1 / 2)
    (ha : a = 1 + stickyGain U / √(α : ℝ) * θ) (hp : 0 < a)
    (hk : k = θ ^ 2 * (stickyGain U / √(α : ℝ)) * (1 - α) - θ ^ 2) :
    let d := raiseError P N B u θ a k
    ContinuousOn (d F) (Ici 0) ∧
    ∃ f' : ℝ → ℝ, ∀ t, 0 ≤ t → HasDerivWithinAt (d F) (f' t) (Ici t) t ∧
      f' t ≤ localGenerator α u A (fun G => d G t) F := by
  intro d
  let m := readMean P N B u
  obtain ⟨hm, he, _⟩ := scoreGenerator α hα Ω P N B h u A F hf.read
  have maps (t : ℝ) : MapsTo (fun x => a * x) (Ici t) (Ici (a * t)) :=
    fun _ hx => mul_le_mul_of_nonneg_left hx hp.le
  constructor
  · have hc := hm.1.comp (show ContinuousOn (fun x => a * x) (Ici 0) by fun_prop)
      (show MapsTo _ _ (Ici 0) from by simpa only [mul_zero] using maps 0)
    exact (he θ).1.sub (Real.continuous_exp.comp_continuousOn
      (((continuousOn_const (c := θ)).mul hc).sub (by fun_prop)))
  refine ⟨fun t => localGenerator α u A (fun G => m G t) (expRead θ F) -
    Real.exp (θ * m F (a * t) - k * t) *
      (θ * (localGenerator α u A (fun G => m G (a * t)) F * a) - k),
    fun t ht => ⟨?_, ?_⟩⟩
  · have hl : HasDerivWithinAt (fun x => a * x) a (Ici t) t := by
      simpa using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt (s := Ici t)
    have hr : HasDerivWithinAt (fun x => k * x) k (Ici t) t := by
      simpa using ((hasDerivAt_id' t).const_mul k).hasDerivWithinAt (s := Ici t)
    have hh := (hm.2 (a * t) (mul_nonneg hp.le ht)).2.comp t hl (maps t)
    exact ((he θ).2 t ht).2.sub ((hh.const_mul θ).sub hr).exp
  · have hb := gain_exp h hα hf hu hU hθ (a * t)
    have hx := mul_le_mul_of_nonneg_left hb (Real.exp_pos (θ * m F (a * t) - k * t)).le
    have e : localGenerator α u A (fun G => d G t) F =
        localGenerator α u A (fun G => m G t) (expRead θ F) -
          Real.exp (θ * m F (a * t) - k * t) * ∑ p ∈ tags A, (intensity α p.2 : ℝ) *
            (Real.exp (θ * gain P N B u F (a * t) p) - 1) := by
      rw [localGenerator, localGenerator, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hg : Real.exp (θ * m (F ∘ siteLaunch u p) (a * t) - k * t) =
          Real.exp (θ * m F (a * t) - k * t) *
            Real.exp (θ * gain P N B u F (a * t) p) := by
        rw [← Real.exp_add]
        congr 1
        simp only [gain, m]
        ring
      change (intensity α p.2 : ℝ) * ((m (expRead θ (F ∘ siteLaunch u p)) t -
        Real.exp (θ * m (F ∘ siteLaunch u p) (a * t) - k * t)) -
          (m (expRead θ F) t - Real.exp (θ * m F (a * t) - k * t))) =
        (intensity α p.2 : ℝ) * (m (expRead θ (F ∘ siteLaunch u p)) t -
          m (expRead θ F) t) - _
      rw [hg]
      ring
    rw [e]
    simp only [← ha, ← hk] at hx
    change _ - Real.exp (θ * m F (a * t) - k * t) * _ ≤ _
    simp only [m] at hx ⊢
    linarith

lemma raise_comparison (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ))
    (hu : √(α : ℝ) * |u| ≤ U) (hU : 0 ≤ U)
    (hθ : |θ| * (stickyGain U / √(α : ℝ)) ≤ 1 / 2)
    (ha : a = 1 + stickyGain U / √(α : ℝ) * θ) (hp : 0 < a)
    (hk : k = θ ^ 2 * (stickyGain U / √(α : ℝ)) * (1 - α) - θ ^ 2) :
    RaiseComparison α u (raiseError P N B u θ a k) (readLevel θ) := by
  refine ⟨fun {A F} hf => ?_, fun {A F} hf p => ?_, fun T => ?_,
    fun hf => raise_slope h hα hf hu hU hθ ha hp hk⟩
  · rw [raiseError, mul_zero, mul_zero, sub_zero, read_initial h, read_initial h, expRead,
      sub_self]
  · have h₀ := gain_nonneg h hα hf.read u 0 p
    have h₁ := gain_sticky h hα hf.read hu 0 p
    rw [gain, read_initial h, read_initial h] at h₀ h₁
    have h₂ : |(F ∘ siteLaunch u p) 0| ≤ |F 0| + stickyGain U / √(α : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [neg_le_abs (F 0), le_abs_self (F 0)]
    unfold readLevel
    refine (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans ?_
    linarith
  · refine ⟨siteMoment P N B u |θ| T, integral_nonneg fun _ => (Real.exp_pos _).le,
      fun {A F} hf t _ ht => ?_⟩
    unfold raiseError
    rw [← control_mean h]
    refine (sub_le_self _ (Real.exp_pos _).le).trans
      (integral_mono_ae ((hf.read.test_exp θ).integrable h u t) (control_int h _ _ _ _ _) ?_)
    filter_upwards [profile_nonneg h, profile_increases h] with ω hn hm
    obtain ⟨i, hi, hb⟩ := hf.read.height _ (hn u t)
    refine le_trans ?_ (control_le A (Real.exp_pos _).le (abs_nonneg θ) (hm u ht) hi)
    simp only [expRead, ← Real.exp_add, readLevel, Real.exp_le_exp, ← mul_add]
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)

/-- **The centred exponential bound on the physical clock**, uniform in the fraction. -/
theorem score_moment (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ))
    (hu : √(α : ℝ) * |u| ≤ U) (hU : 0 ≤ U)
    (hθ : |θ| * (stickyGain U / √(α : ℝ)) ≤ 1 / 2) (z : ℤ) (ht : 0 ≤ t) :
    readMean P N B u (expRead θ fun f => f z) t ≤
      Real.exp (θ * readMean P N B u (fun f => f z) t + (1 + stickyGain U ^ 2) * θ ^ 2 * t) := by
  have hd := Real.sqrt_pos.mpr hα
  let K := stickyGain U / √(α : ℝ)
  let a := 1 + K * θ
  let m := readMean P N B u (fun f => f z)
  have hD : 0 < stickyGain U := by unfold stickyGain; positivity
  have hK : 0 < K := div_pos hD hd
  have hp : 0 < a := by
    have := mul_le_mul_of_nonneg_right (neg_le_abs θ) hK.le
    simp only [a, K] at this ⊢
    linarith
  have hc := (raise_comparison h hα hu hU hθ rfl hp rfl).nonpos (raise_site z) ht
  refine (sub_nonpos.mp hc).trans (Real.exp_le_exp.mpr ?_)
  have eK : K * (stickyGain U * √(α : ℝ)) = stickyGain U ^ 2 := by
    simp only [K]; field_simp
  have hb : θ * (m (a * t) - m t) ≤
      θ ^ 2 * K * (1 - α) * t + stickyGain U ^ 2 * θ ^ 2 * t := by
    rcases le_total 0 θ with q | q
    · have hle : t ≤ a * t := by
        simp only [a]; linarith [mul_nonneg (mul_nonneg hK.le q) ht]
      have := mul_le_mul_of_nonneg_left (mean_window h hα hu z ht hle).2 q
      refine this.trans_eq ?_
      simp only [a]
      linear_combination θ ^ 2 * t * eK
    · have hle : a * t ≤ t := by
        simp only [a]
        linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hK.le q) ht]
      have := mul_le_mul_of_nonneg_left
        (mean_window h hα hu z (mul_nonneg hp.le ht) hle).2 (neg_nonneg.mpr q)
      refine (by simp only [m]; ring : θ * (m (a * t) - m t) = -θ * (m t - m (a * t))).trans_le
        (this.trans_eq ?_)
      simp only [a]
      linear_combination θ ^ 2 * t * eK
  simp only [m, a, K] at hb ⊢
  linarith

end TetrominoDeposition.Mix
