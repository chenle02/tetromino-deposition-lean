/-
Le Chen. Proof of L:power-range-tests on the clocks: all segments
of one piece at once. The dyadic induction stops at the sticky duration one. Book, Chapter 14,
L:power-range-tests, Steps 1 to 3.
-/
module

public import TetrominoDeposition.Mix.MedianStrip
public import TetrominoDeposition.Mix.MedianQuiet
public import TetrominoDeposition.Cell.DyadicTotal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

/-- `dyadic_total` with any shortest duration m. -/
lemma dyadic_from {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {v : ℝ → ℝ} {ν J w L e Y m : ℝ}
    (hc : MarkedClocks α P N M) (hm : 0 < m) (hJ : 0 < J) (hL : 0 < L) (he : 0 < e) (d : Time)
    (hp : ∀ s : Time, m ≤ (s:ℝ) → (s:ℝ) ≤ L → ∀ t : Time,
      P.real (spatialFailure N M v d ν J w (pieceTolerance L e s) t s) ≤ Y*((s:ℝ)/L)^2)
    (hl : ∀ s : Time, m ≤ (s:ℝ) → (s:ℝ) ≤ L → (s:ℝ) ≤ 2*m → ∀ t : Time,
      P.real (intervalFailure N M v d ν J w (pieceTolerance L e s) t s) ≤
        P.real (spatialFailure N M v d ν J w (pieceTolerance L e s) t s) + Y*((s:ℝ)/L)^2)
    (s : Time) (hs : m ≤ (s:ℝ)) (hs' : (s:ℝ) ≤ L) (t : Time) :
    P.real (intervalFailure N M v d ν J w (pieceTolerance L e s) t s) ≤ 2*Y*((s:ℝ)/L)^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((s:ℝ)/m)
  rw [div_lt_iff₀ hm] at hk
  induction k generalizing s t with
  | zero => simp only [Nat.cast_zero, zero_mul] at hk; linarith
  | succ k ih =>
    by_cases h : (s:ℝ) ≤ 2*m
    · linarith only [hl s hs hs' h t,hp s hs hs' t]
    have hh : ((s/2:Time):ℝ) = (s:ℝ)/2 := by simp
    push_cast at hk
    have h₁ : m ≤ ((s/2:Time):ℝ) := by linarith
    have h₂ : ((s/2:Time):ℝ) ≤ L := by linarith
    have h₃ : ((s/2:Time):ℝ) < k*m := by linarith
    refine (split_failure hc hJ hL (hm.trans_le hs) he v ν w d t).trans ?_
    refine (add_le_add (hp s hs hs' t)
      (add_le_add (ih _ h₁ h₂ t h₃) (ih _ h₁ h₂ (t+s/2) h₃))).trans ?_
    rw [hh]
    exact le_of_eq (by ring)

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {H : TailParameters}
  {a u T R A r q L D₀ h C D w V ν : ℝ}

lemma tolerance_units (hL : 0 ≤ L) (e : ℝ) (s : Time) :
    pieceTolerance (X.physical L) (C*e/X.d) s = C*pieceTolerance L e (X.α*s)/X.d := by
  rw [pieceTolerance, pieceTolerance, physical_cast X hL]
  have : (s:ℝ)/(L/X.α) = X.α*s/L := by rw [div_div_eq_mul_div, mul_comm]
  rw [this]
  ring

/-- All segments of one piece of sticky length L, at one slope of the list. -/
theorem clock_interval (hf : RangeFrame H X.speed a u T R A r q L D₀ h)
    (hS : StickyLaw X H a T q C D) (hw : rangeSlope X.speed a u L h R w) (hν : |ν| ≤ X.α)
    (hV : X.speed w ≤ V) (hV0 : 0 ≤ V) (hT : 8 + 4*V ≤ tp T 248)
    (hq : 2*Real.exp (5 - tp T 248/4) ≤ T^(-15*q)) (d t : Time) :
    X.law.real (intervalFailure X.N X.B (gear X) d ν (R^8*D₀) (w/X.d) (C^3*(A*h)/X.d) t
      (X.physical L)) ≤ 8*stripBudget R r q := by
  have ho := hf.ord
  have hd := unit_pos X
  have hα : (0:ℝ) < X.α := X.pos
  have hL := zero_lt_one.trans_le hf.duration
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hA := zero_lt_one.trans_le ho.big
  have hR := zero_lt_one.trans_le ho.period
  have hD := zero_lt_one.trans_le hf.bigD
  have hC0 := zero_lt_one.trans_le hS.one
  have hT0 := zero_lt_one.trans_le hf.time
  have hb := budget_pos hR (zero_lt_one.trans_le hf.level) q
  have hJ : 2 ≤ R^8*D₀ := by
    have h₁ := pow_le_pow_right₀ ho.period (by decide : (1:ℕ) ≤ 8)
    rw [pow_one] at h₁
    exact (by linarith only [h₁,ho.ratio] : 2 ≤ R^8).trans
      (le_mul_of_one_le_right (by positivity) hf.bigD)
  have hpL : (X.physical L:ℝ) = L/X.α := physical_cast X hL.le
  have hpL0 : (0:ℝ) < X.physical L := by rw [hpL]; positivity
  have he : 0 < C^3*(A*h)/X.d := by positivity
  have conv {s : Time} (h1 : (X.α:ℝ)⁻¹ ≤ s) (h2 : (s:ℝ) ≤ X.physical L) :
      1 ≤ X.α*(s:ℝ) ∧ X.α*(s:ℝ) ≤ L ∧ (s:ℝ)/X.physical L = X.α*s/L := by
    refine ⟨?_,?_,?_⟩
    · have := mul_le_mul_of_nonneg_left h1 hα.le
      rwa [mul_inv_cancel₀ hα.ne'] at this
    · have := mul_le_mul_of_nonneg_left h2 hα.le
      rwa [back_physical X hL.le] at this
    · rw [hpL, div_div_eq_mul_div, mul_comm]
  have hp (s : Time) (h1 : (X.α:ℝ)⁻¹ ≤ s) (h2 : (s:ℝ) ≤ X.physical L) (t : Time) :
      X.law.real (spatialFailure X.N X.B (gear X) d ν (R^8*D₀) (w/X.d)
        (pieceTolerance (X.physical L) (C^3*(A*h)/X.d) s) t s) ≤
          4*stripBudget R r q*((s:ℝ)/X.physical L)^2 := by
    obtain ⟨k1,k2,k3⟩ := conv h1 h2
    have hst := clock_strips hf hS hw k1 k2
    rw [physical_back] at hst
    rw [tolerance_units hL.le, k3, mul_assoc 4]
    refine spatial_union hst (by linarith) ?_ (by positivity) ν d t
    have := tolerance_pos (mul_pos hA hh) (zero_lt_one.trans_le k1) hL
    positivity
  have hl (s : Time) (h1 : (X.α:ℝ)⁻¹ ≤ s) (h2 : (s:ℝ) ≤ X.physical L) (h3 : (s:ℝ) ≤ 2*(X.α:ℝ)⁻¹)
      (t : Time) : X.law.real (intervalFailure X.N X.B (gear X) d ν (R^8*D₀) (w/X.d)
        (pieceTolerance (X.physical L) (C^3*(A*h)/X.d) s) t s) ≤
      X.law.real (spatialFailure X.N X.B (gear X) d ν (R^8*D₀) (w/X.d)
        (pieceTolerance (X.physical L) (C^3*(A*h)/X.d) s) t s) +
          4*stripBudget R r q*((s:ℝ)/X.physical L)^2 := by
    obtain ⟨k1,k2,k3⟩ := conv h1 h2
    have h4 : X.α*(s:ℝ) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left h3 hα.le
      rwa [mul_left_comm, mul_inv_cancel₀ hα.ne', mul_one] at this
    have h5 : tp T 248 ≤ C^3*pieceTolerance L (A*h) (X.α*s) := by
      have h6 := strip_lower hf.time k1 k2 (hf.length.trans hf.ceiling) hf.height ho.big
      have h7 := (le_mul_of_one_le_right (tp_pos hf.time 248).le
        (Real.one_le_rpow k1 (by norm_num : (0:ℝ) ≤ 1/4))).trans h6
      exact h7.trans (le_mul_of_one_le_left ((tp_pos hf.time _).le.trans h7)
        (one_le_pow₀ hS.one))
    rw [tolerance_units hL.le, k3]
    refine (leaf_clock X h4 hν hJ hV hV0 (hT.trans h5)).trans (add_le_add_right ?_ _)
    have h8 : Real.exp (5 - C^3*pieceTolerance L (A*h) (X.α*s)/4) ≤ Real.exp (5 - tp T 248/4) :=
      Real.exp_le_exp.mpr (by linarith)
    have h9 : T^2*T^(-15*q) ≤ stripBudget R r q*(X.α*s/L)^2 := by
      refine very_small_budget hf.time hf.level hf.levelHi (by linarith only [ho.moment]) hR
        hf.period k1 k2 ?_
      rw [← Real.rpow_two]
      exact (hf.length.trans hf.ceiling).trans
        (Real.rpow_le_rpow_of_exponent_le hf.time (by norm_num : (1002:ℝ)/1000 ≤ 2))
    have h10 := mul_le_mul hf.strip (h8.trans (by linarith : _ ≤ T^(-15*q)/2))
      (Real.exp_pos _).le (sq_nonneg T)
    linarith only [h9,h10]
  have hm := dyadic_from X.clocks (inv_pos.mpr hα) (by linarith : 0 < R^8*D₀) hpL0 he d hp hl
    (X.physical L) (by
      rw [hpL, inv_eq_one_div]
      exact div_le_div_of_nonneg_right hf.duration hα.le) le_rfl t
  rw [pieceTolerance,div_self hpL0.ne',Real.one_rpow,mul_one,one_pow,mul_one] at hm
  exact hm.trans_eq (by ring)

end TetrominoDeposition.Mix
