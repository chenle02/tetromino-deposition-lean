/-
Le Chen. Proof of L:mix-redraw, first part: a maximal bound for sums of
independent increments, by stopping the exponential when the level is first reached. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RedrawTarget
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

/-- A partial sum of length at most k has reached c. -/
def reached (c : ℝ) (k : ℕ) (x : ℕ → ℝ) : Prop := ∃ j ≤ k, c ≤ ∑ i ∈ Finset.range j, x i

open scoped Classical in
/-- The product of the factors exp(x_i - v_i), stopped when the sum reaches c. -/
def stoppedExp (c : ℝ) (v x : ℕ → ℝ) : ℕ → ℝ≥0∞
  | 0 => 1
  | k+1 => if reached c k x then stoppedExp c v x k
      else stoppedExp c v x k * ENNReal.ofReal (Real.exp (x k - v k))

variable {c : ℝ} {v x x' : ℕ → ℝ} {k : ℕ}

lemma reached_congr (h : ∀ i < k, x i = x' i) : reached c k x ↔ reached c k x' := by
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [Finset.sum_congr rfl fun i hi => h i ((Finset.mem_range.mp hi).trans_le hj)]

lemma stoppedExp_congr (h : ∀ i < k, x i = x' i) : stoppedExp c v x k = stoppedExp c v x' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h' : ∀ i < k, x i = x' i := fun i hi => h i (hi.trans k.lt_succ_self)
    have hr := propext (reached_congr (c := c) h')
    unfold stoppedExp
    rw [ih h', h k k.lt_succ_self]
    by_cases hc : reached c k x
    · simp [hc, hr ▸ hc]
    · simp [hc, hr ▸ hc]

lemma reached_meas (c : ℝ) (k : ℕ) : MeasurableSet {x : ℕ → ℝ | reached c k x} := by
  simp only [reached, ofPred_exists, ← exists_prop]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)

lemma stoppedExp_meas (c : ℝ) (v : ℕ → ℝ) (k : ℕ) :
    Measurable fun x : ℕ → ℝ => stoppedExp c v x k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact Measurable.ite (reached_meas c k) ih (ih.mul (by fun_prop))

/-- Before the level is reached the product is that of the full sum. -/
lemma stoppedExp_eq (h : ¬ reached c k x) : stoppedExp c v x (k+1) =
    ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range (k+1), (x i - v i))) := by
  induction k with
  | zero => simp [stoppedExp, h]
  | succ k ih =>
    have h' : ¬ reached c k x := fun ⟨j, hj, hc⟩ => h ⟨j, hj.trans k.le_succ, hc⟩
    rw [stoppedExp, ite_eq_right h, ih h', Finset.sum_range_succ _ (k+1), Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Once the level is reached the stopped product is large. -/
lemma le_stoppedExp (hv : ∀ i, 0 ≤ v i) (h : reached c k x) :
    ENNReal.ofReal (Real.exp (c - ∑ i ∈ Finset.range k, v i)) ≤ stoppedExp c v x k := by
  induction k with
  | zero =>
    obtain ⟨j, hj, hc⟩ := h
    obtain rfl := Nat.le_zero.mp hj
    rw [Finset.sum_range_zero] at hc ⊢
    simpa [stoppedExp] using hc
  | succ k ih =>
    by_cases hk : reached c k x
    · rw [stoppedExp, ite_eq_left hk]
      refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (ih hk)
      rw [Finset.sum_range_succ]
      linarith [hv k]
    · rw [stoppedExp_eq hk]
      obtain ⟨j, hj, hc⟩ := h
      obtain rfl | hj := hj.eq_or_lt
      · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        rw [Finset.sum_sub_distrib]
        linarith
      · exact (hk ⟨j, Nat.le_of_lt_succ hj, hc⟩).elim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

lemma stoppedExp_mean (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (he : ∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (X i ω - v i)) ∂P) ≤ 1) (c : ℝ) (k : ℕ) :
    (∫⁻ ω, stoppedExp c v (fun i => X i ω) k ∂P) ≤ 1 := by
  classical
  induction k with
  | zero => simp [stoppedExp]
  | succ k ih =>
    refine le_trans ?_ ih
    have hm : Measurable fun ω i => X i ω := Measurable.of_eval hX
    let U := fun ω => stoppedExp c v (fun i => X i ω) k
    let S := {ω | reached c k fun i => X i ω}
    have mS : MeasurableSet S := (reached_meas c k).preimage hm
    have mU : Measurable U := (stoppedExp_meas c v k).comp hm
    -- the past as a function of the first k variables
    let φ : (Finset.range k → ℝ) → ℕ → ℝ := fun y i => if h : i ∈ Finset.range k then y ⟨i, h⟩ else 0
    have mφ : Measurable φ := Measurable.of_eval fun i => by
      by_cases h : i ∈ Finset.range k
      · have he : (fun y => φ y i) = fun y => y ⟨i, h⟩ := by
          funext y; simp [φ, Finset.mem_range.mp h]
        exact he ▸ measurable_pi_apply _
      · have he : (fun y => φ y i) = fun _ => 0 := by
          funext y; simp [φ, show ¬ i < k from fun hk => h (Finset.mem_range.mpr hk)]
        exact he ▸ measurable_const
    let ψ : (ℕ → ℝ) → ℝ≥0∞ := fun x => {x | reached c k x}ᶜ.indicator (fun x => stoppedExp c v x k) x
    have mψ : Measurable ψ := (stoppedExp_meas c v k).indicator (reached_meas c k).compl
    have hφ (ω) : ψ (φ fun i => X i ω) = Sᶜ.indicator U ω := by
      have h : ∀ i < k, φ (fun i => X i ω) i = X i ω := fun i hi => by simp [φ, hi]
      by_cases hS : reached c k fun i => X i ω
      · simp [ψ, S, hS, reached_congr h, indicator]
      · simp [ψ, S, U, hS, reached_congr h, indicator, stoppedExp_congr h]
    have hind : IndepFun (Sᶜ.indicator U)
        (fun ω => ENNReal.ofReal (Real.exp (X k ω - v k))) P := by
      have h := (hi.indepFun_finset (Finset.range k) {k} (by simp) hX).comp (mψ.comp mφ)
        (show Measurable fun y : ({k} : Finset ℕ) → ℝ =>
          ENNReal.ofReal (Real.exp (y ⟨k, Finset.mem_singleton_self k⟩ - v k)) by fun_prop)
      exact h.congr (ae_of_all _ hφ) (ae_of_all _ fun _ => rfl)
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (mU.indicator mS.compl)
      (show Measurable fun ω => ENNReal.ofReal (Real.exp (X k ω - v k)) by fun_prop) hind
    have hs : ∀ ω, stoppedExp c v (fun i => X i ω) (k+1) = S.indicator U ω +
        (Sᶜ.indicator U * fun ω => ENNReal.ofReal (Real.exp (X k ω - v k))) ω := by
      intro ω
      by_cases hS : reached c k fun i => X i ω
      · simp [stoppedExp, S, U, hS, indicator]
      · simp [stoppedExp, S, U, hS, indicator]
    have h1 : (∫⁻ ω, stoppedExp c v (fun i => X i ω) (k+1) ∂P) =
        (∫⁻ ω, S.indicator U ω ∂P) + ∫⁻ ω, (Sᶜ.indicator U *
          fun ω => ENNReal.ofReal (Real.exp (X k ω - v k))) ω ∂P := by
      rw [← lintegral_add_left (mU.indicator mS)]
      exact lintegral_congr hs
    rw [h1]
    have h2 : (∫⁻ ω, (Sᶜ.indicator U * fun ω => ENNReal.ofReal (Real.exp (X k ω - v k))) ω ∂P) ≤
        ∫⁻ ω, Sᶜ.indicator U ω ∂P := hmul.le.trans (mul_le_of_le_one_right' (he k))
    refine (add_le_add_right h2 _).trans_eq ?_
    rw [← lintegral_add_left (mU.indicator mS)]
    exact lintegral_congr fun ω => congrFun (indicator_self_add_compl S U) ω

/-- Sums of independent variables with E exp(X_i) ≤ exp(v_i) reach the level c with
probability at most exp(Σ v_i - c). No mean is assumed. -/
theorem maximal_sum (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hv : ∀ i, 0 ≤ v i)
    (he : ∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (X i ω)) ∂P) ≤ ENNReal.ofReal (Real.exp (v i)))
    (c : ℝ) (k : ℕ) :
    P {ω | ∃ j ≤ k, c ≤ ∑ i ∈ Finset.range j, X i ω} ≤
      ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range k, v i - c)) := by
  have hm : Measurable fun ω i => X i ω := Measurable.of_eval hX
  have he' : ∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (X i ω - v i)) ∂P) ≤ 1 := by
    intro i
    simp only [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_mul_const _ (by have := hX i; fun_prop)]
    refine (mul_le_mul_left (he i) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  let a := ENNReal.ofReal (Real.exp (c - ∑ i ∈ Finset.range k, v i))
  have h := mul_meas_ge_le_lintegral₀ (μ := P)
    ((stoppedExp_meas c v k).comp hm).aemeasurable a
  have hsub : {ω | ∃ j ≤ k, c ≤ ∑ i ∈ Finset.range j, X i ω} ⊆
      {ω | a ≤ stoppedExp c v (fun i => X i ω) k} := fun ω hω => le_stoppedExp hv hω
  have hb := (mul_le_mul_right (measure_mono hsub) a).trans
    (h.trans (stoppedExp_mean hX hi he' c k))
  have ha : ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range k, v i - c)) = a⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_sub]
  rw [ha, ENNReal.le_inv_iff_mul_le, mul_comm]
  exact hb

open Graphical (Counts Time)

/-- The noise of one grid cell (g (i+1), g i] at the site p i, or zero if the cell is skipped. -/
def gridTerm (g : ℕ → Time) (p : ℕ → Option ℤ) (w : Noise) (i : ℕ) : ℝ :=
  (p i).elim 0 fun z => w z (g i) - w z (g (i+1))

omit [IsProbabilityMeasure P] in
/-- Increments along a decreasing sequence of times are independent. -/
lemma antitone_increments {V : Time → Ω → ℝ} (h : HasIndepIncrements V P) {g : ℕ → Time}
    (hg : Antitone g) : iIndepFun (fun i ω => V (g i) ω - V (g (i+1)) ω) P := by
  rw [iIndepFun_iff_finset]
  intro s
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  have hlt (i : s) : (i : ℕ) < n := Finset.mem_range.mp (hn i.2)
  have h1 := h n (fun j => g (n - j)) fun i j hij => hg (Nat.sub_le_sub_left hij n)
  have h2 := h1.precomp (g := fun i : s => (⟨n - 1 - i, by have := hlt i; omega⟩ : Fin n))
    fun i j hij => Subtype.ext (by
      have := hlt i; have := hlt j; have := congrArg Fin.val hij; simp only at this; omega)
  refine h2.congr fun i => ae_of_all _ fun ω => ?_
  have hi := hlt i
  simp only [Fin.val_succ, Fin.val_castSucc, Finset.restrict]
  rw [show n - (n - 1 - (i : ℕ) + 1) = i by omega, show n - (n - 1 - (i : ℕ)) = i + 1 by omega]

variable {N : Ω → Counts} {W : Ω → Noise}

lemma cells_indep (h : StickyNoise P N W) {g : ℕ → Time} (hg : Antitone g) :
    iIndepFun (fun (a : ℤ × ℕ) ω => W ω a.1 (g a.2) - W ω a.1 (g (a.2+1))) P := by
  have hm (z : ℤ) (t : Time) : Measurable fun ω => W ω z t := h.measurable.eval.eval
  refine iIndepFun_uncurry' (X := fun z i ω => W ω z (g i) - W ω z (g (i+1)))
    (fun z i => (hm _ _).sub (hm _ _)) ?_ fun z => antitone_increments (h.increments z) hg
  exact h.sites.comp (fun _ v i => v (g i) - v (g (i+1))) fun _ => by fun_prop

/-- The noise along a deterministic path on a grid, from the latest age down, stays below c
at every grid age but for a probability 2 exp((e/2) length - c). -/
theorem grid_max (h : StickyNoise P N W) {g : ℕ → Time} (hg : Antitone g)
    (p : ℕ → Option ℤ) (c : ℝ) (k : ℕ) :
    P {ω | ∃ j ≤ k, c ≤ |∑ i ∈ Finset.range j, gridTerm g p (W ω) i|} ≤
      ENNReal.ofReal (2 * Real.exp (Real.exp 1 / 2 * ((g 0 : ℝ) - g k) - c)) := by
  have hm (z : ℤ) (t : Time) : Measurable fun ω => W ω z t := h.measurable.eval.eval
  let v : ℕ → ℝ := fun i => Real.exp 1 / 2 * ((g i : ℝ) - g (i+1))
  have hd (i) : 0 ≤ (g i : ℝ) - g (i+1) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hg i.le_succ))
  have hv (i) : 0 ≤ v i := mul_nonneg (by positivity) (hd i)
  have hs : ∑ i ∈ Finset.range k, v i = Real.exp 1 / 2 * ((g 0 : ℝ) - g k) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' fun i => (g i : ℝ)]
  have one (θ : ℝ) (hθ : |θ| = 1) :
      P {ω | ∃ j ≤ k, c ≤ ∑ i ∈ Finset.range j, θ * gridTerm g p (W ω) i} ≤
        ENNReal.ofReal (Real.exp (Real.exp 1 / 2 * ((g 0 : ℝ) - g k) - c)) := by
    rw [← hs]
    have hmX (i) : Measurable fun ω => θ * gridTerm g p (W ω) i := by
      unfold gridTerm
      cases p i with
      | none => simp
      | some z => exact ((hm _ _).sub (hm _ _)).const_mul θ
    refine maximal_sum hmX ?_ hv ?_ c k
    · have h1 := (cells_indep h hg).precomp (g := fun i : ℕ => ((p i).getD 0, i))
        fun i j hij => (Prod.ext_iff.mp hij).2
      have h2 := h1.comp (fun i x => θ * (p i).elim 0 fun _ => x) fun i => by
        cases p i with
        | none => simp
        | some z => exact measurable_id.const_mul θ
      refine h2.congr fun i => ae_of_all _ fun ω => ?_
      simp only [Function.comp_def, gridTerm]
      cases p i <;> simp
    · intro i
      unfold gridTerm
      cases p i with
      | none => simpa using hv i
      | some z =>
        obtain ⟨hi, hb⟩ := h.exponential z (g (i+1)) (g i) (hg i.le_succ) θ hθ.le
        simp only [Option.elim]
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal (hb.trans_eq ?_)
        rw [← sq_abs θ, hθ]
        simp [v]
  have hsub : {ω | ∃ j ≤ k, c ≤ |∑ i ∈ Finset.range j, gridTerm g p (W ω) i|} ⊆
      {ω | ∃ j ≤ k, c ≤ ∑ i ∈ Finset.range j, 1 * gridTerm g p (W ω) i} ∪
      {ω | ∃ j ≤ k, c ≤ ∑ i ∈ Finset.range j, -1 * gridTerm g p (W ω) i} := by
    rintro ω ⟨j, hj, hc⟩
    rcases le_abs.mp hc with hc | hc
    · exact Or.inl ⟨j, hj, by simpa using hc⟩
    · exact Or.inr ⟨j, hj, by simpa using hc⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (one 1 (by simp)) (one (-1) (by simp))).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

end TetrominoDeposition.Mix
