/-
Le Chen. Charging successful choices once and the remaining failure at the last index. Book,
Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FirstSuccessSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {c H L : ℝ}

private lemma last_failure (hc : 0 < c) (hL : 0 < L) :
    ∀ᶠ T : ℝ in atTop, ∃ n : ℕ, 1 ≤ n ∧ (n:ℝ) ≤ T^((1:ℝ)/4) ∧
      L*T^4*Real.sqrt (4*Real.exp (-c*n)) ≤ 1 := by
  have ht := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 16 (c/4)
    (by positivity)).comp ht).const_mul (2*L)
  rw [mul_zero] at he
  filter_upwards [eventually_ge_atTop (0:ℝ),ht.eventually (eventually_ge_atTop 2),
    he.eventually_le_const zero_lt_one] with T hT hq h
  let q := T^((1:ℝ)/4)
  let n := ⌊q⌋₊
  have hq' : 2 ≤ q := hq
  have hn : q < (n:ℝ)+1 := Nat.lt_floor_add_one q
  have hn' : 1 ≤ (n:ℝ) := by linarith only [hq',hn]
  refine ⟨n,by exact_mod_cast hn',Nat.floor_le (by linarith only [hq']),?_⟩
  have hp : q^(16:ℝ) = T^4 := by
    unfold q
    rw [← Real.rpow_mul hT,show (1:ℝ)/4*16 = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  change 2*L*(q^(16:ℝ)*Real.exp (-(c/4)*q)) ≤ 1 at h
  rw [hp] at h
  have h₄ : Real.sqrt 4 = 2 := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),h₄,← Real.exp_half,← mul_assoc]
  refine le_trans ?_ h
  rw [← mul_assoc (2*L),show L*T^4*2 = 2*L*T^4 by ring]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (show q ≤ 2*n by linarith only [hn,hn']) hc.le]

lemma first_success (hc : 0 < c) (hH : 0 < H) (hL : 0 < L) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ {Ω : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {B : ℝ} {E : ℕ → Set Ω},
      1 ≤ B → Integrable Y P → Monotone E → (∀ j, NullMeasurableSet (E j) P) →
      (∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ T^((1:ℝ)/4) → P.real (E j)ᶜ ≤ 4*Real.exp (-c*j)) →
      (∫ ω in E 1, Y ω ∂P) ≤ H*B*P.real (E 1) →
      (∀ j : ℕ, 1 ≤ j → (∫ ω in E (j+1) \ E j, Y ω ∂P) ≤
        H*((j:ℝ)+1)*B*P.real (E (j+1) \ E j)) →
      (∀ j, (∫ ω in (E j)ᶜ, Y ω ∂P) ≤ L*T^4*Real.sqrt (P.real (E j)ᶜ)) →
      (∫ ω, Y ω ∂P) ≤ A*B := by
  obtain ⟨K,hK,hb⟩ := first_success_sum.{v} hc hH
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [last_failure hc hL] with T hT
  obtain ⟨n,hn,hn',hl⟩ := hT
  intro Ω _ P _ Y B E hB hi hm he ht h₁ hstep hfail
  have hs := hb hB hi hm he ht h₁ hstep n hn hn'
  have hf := (hfail n).trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ht n hn hn'))
    (by positivity)).trans (hl.trans hB))
  rw [← integral_add_compl₀ (he n) hi,add_mul,one_mul]
  exact add_le_add hs hf

end TetrominoDeposition.Ages.Diagram
