/-
Le Chen. Count moments. The contribution of a rare event, from the tail of the reach. No
measurability of the event or of the reach is needed. Book, Chapter 16.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TetrominoDeposition.Exchange.CutsFailures

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Exchange.Moments

lemma rare_moment {c C B : ℝ} (hc : 0 < c) (hC : 0 < C) (hB : 0 < B) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Set Ω)
      (f : Ω → ℝ≥0∞) (R : Ω → ℝ) (N : ℝ), 1 ≤ N →
      (∀ ω ∈ E, f ω ≤ ENNReal.ofReal (B*N*(1+R ω))) →
      (∀ y : ℝ, 0 ≤ y → P {ω | C*N+y < R ω} ≤ ENNReal.ofReal (C*Real.exp (-c*y))) →
      ∫⁻ ω, E.indicator (fun ω => f ω ^ k) ω ∂P ≤
        ENNReal.ofReal (K*N^(2*k)) * (P E + ENNReal.ofReal (Real.exp (-c*N))) := by
  let s : ℕ → ℝ := fun m => ((m:ℝ)+1)^k*Real.exp (-c*m)
  have hs : Summable s := by
    have h1 := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul k hc)
    refine (h1.mul_left (Real.exp c)).congr fun m => ?_
    have : Real.exp (-c*m) = Real.exp c*Real.exp (-c*((m+1:ℕ):ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    simp only [s]
    rw [this]
    push_cast
    ring
  have hs0 : ∀ m, 0 ≤ s m := fun m => by positivity
  set T := ∑' m, s m with hT
  have hT0 : 0 ≤ T := tsum_nonneg hs0
  set b := B*(C+3) with hb
  have hb0 : 0 < b := by positivity
  refine ⟨b^k*(1+C*T),by positivity,?_⟩
  intro Ω _ P E f R N hN hf hR
  have hN0 : 0 < N := by linarith
  let A (m : ℕ) : Set Ω := {ω | C*N+(N+m) < R ω}
  set c₀ := ENNReal.ofReal ((b*N^2)^k) with hc₀
  have hA (m : ℕ) : P (A m) ≤ ENNReal.ofReal (C*Real.exp (-c*N)*Real.exp (-c*m)) := by
    refine (hR (N+m) (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc,← Real.exp_add]
    congr 3
    ring
  have hle (ω : Ω) : E.indicator (fun ω => f ω ^ k) ω ≤
      (toMeasurable P E).indicator (fun _ => c₀) ω +
        ∑' m : ℕ, (toMeasurable P (A m)).indicator (fun _ => c₀*ENNReal.ofReal (((m:ℝ)+1)^k)) ω := by
    by_cases hω : ω ∈ E
    swap
    · rw [indicator_of_notMem hω]; exact zero_le
    rw [indicator_of_mem hω]
    rcases le_or_gt (R ω) (C*N+N) with h | h
    · refine le_add_right ?_
      rw [indicator_of_mem (subset_toMeasurable P E hω),hc₀]
      by_cases h0 : 0 ≤ B*N*(1+R ω)
      · refine (pow_le_pow_left (hf ω hω) k).trans ?_
        rw [← ENNReal.ofReal_pow h0]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 ?_ k)
        have : 1+R ω ≤ (C+3)*N := by nlinarith
        calc _ ≤ B*N*((C+3)*N) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by rw [hb]; ring
      · refine (pow_le_pow_left (hf ω hω) k).trans ?_
        rw [ENNReal.ofReal_of_nonpos (not_le.mp h0).le,← ENNReal.ofReal_zero,
          ← ENNReal.ofReal_pow le_rfl]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ le_rfl (by positivity) k)
    · obtain ⟨m,hm⟩ : ∃ m, ⌈R ω-(C*N+N)⌉₊ = m+1 :=
        Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (by linarith)).ne'
      have h1 : (m:ℝ) < R ω-(C*N+N) := Nat.lt_ceil.mp (by omega)
      have h2 : R ω-(C*N+N) ≤ (m:ℝ)+1 := by
        have := Nat.le_ceil (R ω-(C*N+N))
        rw [hm] at this
        exact_mod_cast this
      refine le_add_left (le_trans ?_ (le_tsum _ m))
      have hmA : ω ∈ A m := by change C*N+(N+m) < R ω; linarith
      rw [indicator_of_mem (subset_toMeasurable P (A m) hmA),hc₀,← ENNReal.ofReal_mul (by positivity),
        ← mul_pow]
      have hm0 : (0:ℝ) ≤ m := m.cast_nonneg
      have hR0 : 0 ≤ 1+R ω := by
        have : 0 ≤ C*N := by positivity
        linarith
      have h0 : 0 ≤ B*N*(1+R ω) := by positivity
      refine (pow_le_pow_left (hf ω hω) k).trans ?_
      rw [← ENNReal.ofReal_pow h0]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 ?_ k)
      have h3 : 1+R ω ≤ (C+3)*N*(m+1) := by
        have e1 : 0 ≤ C*N*m := by positivity
        have e2 : (m:ℝ) ≤ N*m := le_mul_of_one_le_left hm0 hN
        nlinarith
      calc _ ≤ B*N*((C+3)*N*(m+1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by rw [hb]; ring
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_add_left (measurable_const.indicator (measurableSet_toMeasurable _ _)),
    lintegral_indicator_const (measurableSet_toMeasurable _ _),measure_toMeasurable,
    lintegral_tsum fun m => (measurable_const.indicator (measurableSet_toMeasurable _ _)).aemeasurable]
  simp only [lintegral_indicator_const (measurableSet_toMeasurable _ _),measure_toMeasurable]
  have h4 : ∑' m : ℕ, c₀*ENNReal.ofReal (((m:ℝ)+1)^k)*P (A m) ≤
      c₀*ENNReal.ofReal (C*T*Real.exp (-c*N)) := by
    calc _ ≤ ∑' m : ℕ, c₀*ENNReal.ofReal (C*Real.exp (-c*N)*s m) := by
          refine tsum_le_tsum fun m => ?_
          rw [mul_assoc]
          refine mul_le_mul_right ((mul_le_mul_right (hA m) _).trans ?_) _
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          simp only [s]; ring
      _ = _ := by
          rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg
            (fun m => mul_nonneg (by positivity) (hs0 m)) (hs.mul_left _),tsum_mul_left]
          congr 2; ring
  refine (add_le_add le_rfl h4).trans ?_
  have e : ENNReal.ofReal (b^k*(1+C*T)*N^(2*k)) = c₀*ENNReal.ofReal (1+C*T) := by
    rw [hc₀,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow b (N^2),← pow_mul]; ring
  have h5 : (1:ℝ≥0∞) ≤ ENNReal.ofReal (1+C*T) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hC.le hT0])
  rw [e,mul_add]
  refine add_le_add (mul_le_mul_left (le_mul_of_one_le_right' h5) _) ?_
  have h6 : 0 ≤ 1+C*T := by positivity
  rw [mul_assoc c₀,← ENNReal.ofReal_mul h6]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end TetrominoDeposition.Exchange.Moments
