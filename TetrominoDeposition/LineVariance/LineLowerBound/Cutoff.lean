/-
Le Chen. L:jar-variance, T:line-variance. The natural cutoff and the sum over positive
separations. Book, Chapter 13.
-/
module

public import TetrominoDeposition.LineVariance.LineLowerBound.Meeting
public import TetrominoDeposition.LineVariance.LineLowerBound.Prices

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.LineVariance.LineLowerBound

open Graphical EveryJar
open AncestorGain (meet)

universe u

/-- Summing up to n uses the upper bound on A at n+1, even when n = t. -/
lemma telescope {A : ℕ → ℝ} {r V : ℝ} (ha : ∀ d, 0 ≤ A d ∧ A d ≤ 2 * V)
    (n : ℕ) (h : ∀ d : ℕ, 1 ≤ d → d ≤ n → r/2 ≤ A (d+1) - A d) :
    (n:ℝ) * r ≤ 4 * V := by
  have hs (j : ℕ) (hj : j ≤ n) : (j:ℝ) * r/2 ≤ A (j+1) - A 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he := h (j+1) (Nat.succ_pos _) hj
      have hf := ih (Nat.le_of_succ_le hj)
      push_cast
      linarith
  linarith [(ha 1).1,(ha (n+1)).2,hs n le_rfl]

/-- Empty range gives a lower bound on 1+V. Otherwise the floor
retains at least half the unfloored number of separations. -/
lemma floor_sum {t ε V r : ℝ} {A : ℕ → ℝ}
    (ht : 0 ≤ t) (hv : 0 ≤ V) (hr : 0 ≤ r) (he : 0 < ε) (he' : ε ≤ 1)
    (ha : ∀ d, 0 ≤ A d ∧ A d ≤ 2*V)
    (h : ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ t → (d:ℝ) ≤ ε*t/(1+V) →
      r/2 ≤ A (d+1) - A d) :
    ε*t < 1+V ∨ r * (ε*t) ≤ 8*V*(1+V) := by
  let n := ⌊ε*t/(1+V)⌋₊
  have hv' : 0 < 1+V := by positivity
  have hf : (n:ℝ) ≤ ε*t/(1+V) := Nat.floor_le (by positivity)
  have hf' : ε*t/(1+V) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases hn : n = 0
  · left
    rw [hn,Nat.cast_zero,zero_add,div_lt_one hv'] at hf'
    exact hf'
  right
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hhalf := (div_le_iff₀ hv').mp
    (show ε*t/(1+V) ≤ 2*n by linarith)
  have hnt : (n:ℝ) ≤ t := hf.trans ((div_le_iff₀ hv').mpr (by
    nlinarith [mul_nonneg ht hv]))
  have hsum := telescope ha (r := r) n fun d hd hdn =>
    h d hd ((Nat.cast_le.mpr hdn).trans hnt) ((Nat.cast_le.mpr hdn).trans hf)
  calc
    _ ≤ r * (2*n*(1+V)) := mul_le_mul_of_nonneg_left hhalf hr
    _ = 2 * ((n:ℝ)*r) * (1+V) := by ring
    _ ≤ 2 * (4*V) * (1+V) := by gcongr
    _ = _ := by ring

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {t : Time} {G : Set Ω} {r C K ε : ℝ}

/-- C6 and the price estimate only need to be compared on the finite
range chosen from V. All prices use the identical good-list event. -/
lemma large_time (s : SummedGain.PriceSum.{u})
    (hm : ∀ x, HeightMoments P N B t x) (hp : ∀ x y, HeightPairs P N B t x y)
    (ht : 0 < (t:ℝ)) (hc : 0 < C) (hk : 0 < K) (he : 0 < ε) (he' : ε ≤ 1)
    (hnum : C * (4/K^2 + ε*(1+K)^2) ≤ 1/4)
    (hmeet : ∀ d : ℕ, 1 ≤ d → ∀ a w η : ℝ, 0 ≤ w →
      P.real {ω | (lineHeight (N ω) (B ω) t 0 : ℝ) ∉ Icc a (a+w)} ≤ η →
      P.real {ω | ¬ meet (N ω) (B ω) t d} ≤ C * (η + (d:ℝ)*(1+w)^2/t))
    (hr : 0 ≤ r) (hg : P.real Gᶜ ≤ 1/4)
    (hprice : ∀ d : ℤ, 1 ≤ d → (d:ℝ) ≤ t → ∀ p : ℤ,
      r * P.real {ω | jarSlope (N ω) (B ω) t d = p ∧ meet (N ω) (B ω) t d ∧ ω ∈ G} ≤
        jarHinge P N B t (d+1) p - jarHinge P N B t d p) :
    let V := lineVariance P N B t
    ε*(t:ℝ) < 1+V ∨ r * (ε*t) ≤ 8*V*(1+V) := by
  intro V
  have hv : 0 ≤ V := variance_nonneg _ _
  let w := K * √(1+V)
  obtain ⟨a,ha⟩ := window ((hm 0).power 2 (by norm_num)) hk
  refine floor_sum ht.le hv hr he he' (moment_bounds hp) ?_
  intro d hd hdt hx
  let E := {ω | meet (N ω) (B ω) t d}
  have hmiss : P.real Eᶜ ≤ 1/4 := by
    refine (hmeet d hd a w (4/K^2) (by unfold w; positivity) ha).trans ?_
    exact le_trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (window_scale ht hv hk (by positivity) hx)) hc.le) hnum
  have hhit := common_event hmiss hg
  have hpay := sum_prices s hm hp d (E ∩ G) r
    (hprice d (by exact_mod_cast hd) (by simpa only [Int.cast_natCast] using hdt))
  exact (show r/2 ≤ r * P.real (E ∩ G) by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hhit hr).trans hpay

end TetrominoDeposition.LineVariance.LineLowerBound
