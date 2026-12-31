/-
Le Chen. Second part of the proof: the variance in physical time and on
the sticky clock at all ages. Large ages are from the fluctuation of order s^(1/3), bounded
ages from T:single-variance. Book, Chapter 19, E:mix-18.
-/
module

public import TetrominoDeposition.Mix.Order.Scores
import TetrominoDeposition.Mix.SingleVarianceProof
import TetrominoDeposition.Mix.LogLower
import TetrominoDeposition.Mix.Merge
import TetrominoDeposition.Cell.FlatClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Order

open Ages (Diagram)

universe u

/-- The age function of the variance is at most s^(2/3), and at least half of it for s ≥ 1. -/
lemma age_two {s : ℝ} (hs : 1 ≤ s) : s * (1 + s) ^ (-(1 / 3) : ℝ) ≤ (s ^ (1 / 3 : ℝ)) ^ 2 ∧
    (s ^ (1 / 3 : ℝ)) ^ 2 ≤ 2 * (s * (1 + s) ^ (-(1 / 3) : ℝ)) := by
  have h0 : 0 < s := by linarith
  have e : (s ^ (1 / 3 : ℝ)) ^ 2 = s * s ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    nth_rewrite 2 [← Real.rpow_one s]
    rw [← Real.rpow_add h0]
    norm_num
  rw [e]
  constructor
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h0 (by linarith) (by norm_num)) h0.le
  · have a : (2 * s) ^ (-(1 / 3) : ℝ) ≤ (1 + s) ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    rw [Real.mul_rpow zero_le_two h0.le] at a
    have b : (1 / 2 : ℝ) ≤ 2 ^ (-(1 / 3) : ℝ) := by
      rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have q := Real.rpow_nonneg h0.le (-(1 / 3) : ℝ)
    nlinarith [mul_le_mul_of_nonneg_right b q]

/-- T:single-variance at the ages α t ≤ s₀, for every version of the flat heights. -/
lemma early_order {s₀ : ℝ} (hs₀ : 1 ≤ s₀) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (α : unitInterval) (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
      ∀ H, FlatSolution P N B H → ∀ t : ℝ≥0,
        let X := fun ω => (H ω 0 t : ℝ)
        let r := (t : ℝ) * (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ)
        MemLp X 2 P ∧ ((α : ℝ) * t ≤ s₀ → c * r ≤ variance X P ∧ variance X P ≤ C * r) := by
  obtain ⟨c, C, γ, hc, hcC, hγ, k⟩ := singleVariance.{u}
  have hC := hc.trans_le hcC
  have h1 : 0 < 1 + s₀ := by linarith
  refine ⟨c / √(1 + s₀), C * (1 + s₀) ^ (1 / 3 : ℝ), by positivity, by positivity, ?_⟩
  intro α S _ P _ N B hm H hH t
  obtain ⟨H', hH', b⟩ := (k α).2 S P N B hm
  obtain ⟨m, lo, hi⟩ := b t
  have e : (fun ω => (H' ω 0 t : ℝ)) =ᵐ[P] fun ω => (H ω 0 t : ℝ) := by
    filter_upwards [hH.2, hH'.2] with ω h h'
    rw [h.2.2 _ h'.2.1]
  refine ⟨(memLp_congr_ae e).1 m, fun ha => ?_⟩
  rw [variance_congr e] at lo hi
  have h0 : 0 ≤ (α : ℝ) * t := mul_nonneg α.2.1 t.2
  have ht : (0 : ℝ) ≤ t := t.2
  have p : 0 < 1 + (α : ℝ) * t := by linarith
  have q1 : (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have q2 : (1 + s₀) ^ (-(1 / 3) : ℝ) ≤ (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos p (by linarith) (by norm_num)
  constructor
  · refine le_trans ?_ lo
    calc c / √(1 + s₀) * (t * (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ)) ≤ c / √(1 + s₀) * (t * 1) := by
          gcongr
      _ = c * t / √(1 + s₀) := by ring
      _ ≤ c * t / √(1 + (α : ℝ) * t) := by gcongr
  · refine hi.trans ?_
    have g : 1 ≤ (1 + (α : ℝ) * t) ^ (2 * γ) := Real.one_le_rpow (by linarith) (by positivity)
    calc C * t / (1 + (α : ℝ) * t) ^ (2 * γ) ≤ C * t := div_le_self (by positivity) g
      _ = C * (1 + s₀) ^ (1 / 3 : ℝ) * (t * (1 + s₀) ^ (-(1 / 3) : ℝ)) := by
          rw [Real.rpow_neg h1.le]
          field_simp
      _ ≤ _ := by gcongr

/-- **Clause 1**, all ages and all fractions, 0 included. -/
theorem clause_one (hF : UniformFluctuation.{u}) : ∃ c C : ℝ, 0 < c ∧ Clause1.{u} c C := by
  obtain ⟨c, C, s₀, hc, hcC, hs₀, F⟩ := hF
  obtain ⟨c', C', hc', hC', E⟩ := early_order.{u} hs₀
  have hC := hc.trans_le hcC
  refine ⟨min c' (c ^ 2), max C' (2 * C ^ 2), lt_min hc' (by positivity), ?_⟩
  intro α S _ P _ N B hm H hH t
  obtain ⟨m, E⟩ := E α S P N B hm H hH t
  have h0 : 0 ≤ (α : ℝ) * t := mul_nonneg α.2.1 t.2
  have r0 : 0 ≤ (t : ℝ) * (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ) := by positivity
  refine ⟨m, ?_⟩
  rcases le_total ((α : ℝ) * t) s₀ with h | h
  · exact widen (min_le_left _ _) (le_max_left _ _) r0 (E h)
  refine widen (min_le_right _ _) (le_max_right _ _) r0 ?_
  have hα : 0 < (α : ℝ) := by
    rcases α.2.1.eq_or_lt with e | e
    · rw [← e, zero_mul] at h; linarith
    · exact e
  let X : Diagram S := ⟨α, hα, P, inferInstance, N, B, hm⟩
  obtain ⟨-, v⟩ := score_variance X hH t m
  obtain ⟨-, f1, f2, f3⟩ := F S X (α * t) h
  change variance (X.score 0 ((α : ℝ) * t) 0 0) P = α * variance (fun ω => (H ω 0 t : ℝ)) P at v
  change √(variance (X.score 0 ((α : ℝ) * t) 0 0) P) ≤ _ at f3
  change _ ≤ √(variance (X.score 0 ((α : ℝ) * t) 0 0) P) at f2
  rw [v] at f2 f3
  have w0 : 0 ≤ (α : ℝ) * variance (fun ω => (H ω 0 t : ℝ)) P :=
    mul_nonneg hα.le (variance_nonneg _ _)
  obtain ⟨a1, a2⟩ := age_two (hs₀.trans h)
  have b0 : 0 ≤ ((α : ℝ) * t) ^ (1 / 3 : ℝ) := Real.rpow_nonneg h0 _
  have lo := pow_le_pow_left₀ (mul_nonneg hc.le b0) (f1.trans f2) 2
  have hi := pow_le_pow_left₀ (Real.sqrt_nonneg _) f3 2
  rw [Real.sq_sqrt w0, mul_pow] at lo hi
  constructor <;> refine le_of_mul_le_mul_left ?_ hα
  · refine le_trans ?_ lo
    calc (α : ℝ) * (c ^ 2 * (t * (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ)))
        = c ^ 2 * ((α : ℝ) * t * (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ)) := by ring
      _ ≤ _ := by gcongr
  · refine hi.trans ?_
    calc C ^ 2 * (((α : ℝ) * t) ^ (1 / 3 : ℝ)) ^ 2
        ≤ C ^ 2 * (2 * ((α : ℝ) * t * (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ))) := by gcongr
      _ = _ := by ring

/-- **E:mix-17 in physical time**, from E:mix-18: for α t ≥ 1 the variance of the height is of the
order α^(-1/3) t^(2/3), with constants common to all positive fractions. -/
theorem physical_large {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (k : Clause1.{u} c C)
    {α : unitInterval} (hα : 0 < (α : ℝ)) (S : Type u) [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool)
    (hm : MarkedClocks α P N B) (H : S → ℤ → ℝ≥0 → ℕ) (hH : FlatSolution P N B H) (t : ℝ≥0)
    (ht : 1 ≤ (α : ℝ) * t) :
    let r := (α : ℝ) ^ (-(1 / 3) : ℝ) * (t : ℝ) ^ (2 / 3 : ℝ)
    c / 2 * r ≤ variance (fun ω => (H ω 0 t : ℝ)) P ∧
      variance (fun ω => (H ω 0 t : ℝ)) P ≤ C * r := by
  intro r
  obtain ⟨-, lo, hi⟩ := k α S P N B hm H hH t
  obtain ⟨a, b⟩ := age_two ht
  have t0 : (0 : ℝ) ≤ t := t.2
  have e : (((α : ℝ) * t) ^ (1 / 3 : ℝ)) ^ 2 = α * r := by
    have e1 : (α : ℝ) * (α : ℝ) ^ (-(1 / 3) : ℝ) = (α : ℝ) ^ (2 / 3 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one (α : ℝ)]
      rw [← Real.rpow_add hα]
      norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hα.le t0), Real.mul_rpow hα.le t0,
      ← mul_assoc, e1]
    norm_num
  rw [e] at a b
  have a' : (t : ℝ) * (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ) ≤ r :=
    le_of_mul_le_mul_left (by linarith) hα
  have b' : r ≤ 2 * ((t : ℝ) * (1 + (α : ℝ) * t) ^ (-(1 / 3) : ℝ)) :=
    le_of_mul_le_mul_left (by linarith) hα
  constructor
  · refine le_trans ?_ lo
    linarith [mul_le_mul_of_nonneg_left b' hc]
  · exact hi.trans (mul_le_mul_of_nonneg_left a' hC)

/-- **E:mix-17 in physical time** is a consequence of the seven clauses. -/
theorem physicalLarge (h : PositiveOrder.{u}) : PhysicalLarge.{u} := by
  obtain ⟨c, C, -, -, hc, hC, -, -, k, -⟩ := h
  refine ⟨c / 2, C, by linarith, by linarith, ?_⟩
  intro α hα S _ P _ N B hm H hH t ht
  exact ⟨(k α S P N B hm H hH t).1,
    physical_large hc.le (hc.trans hC).le k hα S P N B hm H hH t ht⟩

/-- **Clause 2 at α > 0** is Clause 1 there on the sticky clock, with the same constants. -/
theorem variance_at {c C : ℝ} (k : Clause1.{u} c C) {α : unitInterval} (hα : 0 < (α : ℝ)) :
    VarianceAt.{u} α c C := by
  intro S _ P _ G hG s
  obtain ⟨X, rfl, rfl, e⟩ := score_at hα hG
  obtain ⟨-, ⟨U, hu⟩, h⟩ := Cell.flatConstruction.{u}
  have hH := (((h X.α).2 S X.law X.N X.B X.clocks).2.2 U hu).1
  have he : ((unitInterval.toNNReal X.α : ℝ≥0) : ℝ) = X.α := rfl
  have hs : (X.α : ℝ) * (s / unitInterval.toNNReal X.α : ℝ≥0) = s := by
    rw [NNReal.coe_div, he, mul_div_cancel₀ _ hα.ne']
  obtain ⟨m, a, b⟩ := k X.α S X.law X.N X.B X.clocks _ hH (s / unitInterval.toNNReal X.α)
  obtain ⟨m', v⟩ := score_variance X hH _ m
  rw [hs] at m' v a b
  have g : (fun ω => G ω s) =ᵐ[X.law] X.score 0 s 0 0 := by
    filter_upwards [e] with ω h using h s
  have a := mul_le_mul_of_nonneg_left a hα.le
  have b := mul_le_mul_of_nonneg_left b hα.le
  rw [← v] at a b
  dsimp only
  rw [variance_congr g]
  refine ⟨(memLp_congr_ae g).2 m', le_trans (le_of_eq ?_) a, b.trans_eq ?_⟩
  · linear_combination (-c * (1 + (s : ℝ)) ^ (-(1 / 3) : ℝ)) * hs
  · linear_combination (C * (1 + (s : ℝ)) ^ (-(1 / 3) : ℝ)) * hs

end TetrominoDeposition.Mix.Order
