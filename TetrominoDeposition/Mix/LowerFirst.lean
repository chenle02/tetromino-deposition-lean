/-
Le Chen. The first absolute moment is at least of order s^(1/4), from the
gain for sets of prices. Book, Chapter 15, proof of T:uniform-lower.
-/
module

public import TetrominoDeposition.Mix.LowerMeet
public import TetrominoDeposition.Mix.LowerTarget
public import TetrominoDeposition.Cell.DifferencePowers
public import TetrominoDeposition.Cell.ScoreCentered

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix.Lower

open Graphical Cell Competition
open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) (s : ℝ)

lemma gap_score (m : ℕ) (ω : S) :
    priceGap X s m ω = X.d * diffScore X.N X.B (X.physical s) m 0 ω := by
  rw [priceGap, score_line, score_line, zero_div, diffScore]
  ring

lemma gap_mean (m : ℕ) : Integrable (priceGap X s m) X.law ∧ ∫ ω, priceGap X s m ω ∂X.law = 0 := by
  obtain ⟨h₁,h₂⟩ := diff_mean X.clocks (X.physical s) m 0
  rw [show priceGap X s m = fun ω => X.d * diffScore X.N X.B (X.physical s) m 0 ω from
    funext (gap_score X s m), integral_const_mul, h₂, mul_zero]
  exact ⟨h₁.const_mul _,rfl⟩

/-- R_m = 2 U_m(0). -/
lemma gap_moment (m : ℕ) : ∫ ω, |priceGap X s m ω| ∂X.law = 2 * priceCall X s m 0 := by
  obtain ⟨hi,he⟩ := gap_mean X s m
  rw [integral_abs_eq_two_mul_integral_posPart_sub_integral hi, he, sub_zero]
  simp only [priceCall, sub_zero, PosPart.posPart]

lemma gap_fluct (m : ℕ) : ∫ ω, |priceGap X s m ω| ∂X.law ≤ 2 * X.fluct s 0 := by
  have h := spread_upper X.clocks (X.physical s) (0/X.d) m
  have h₁ : ∫ ω, |priceGap X s m ω| ∂X.law = spread X s 0 m := rfl
  rw [h₁, spread_line, fluct_line]
  linarith [mul_le_mul_of_nonneg_left h (scale_pos X).le]

lemma call_int (m : ℕ) (p : ℝ) : Integrable (fun ω => max (priceGap X s m ω - p) 0) X.law :=
  ((gap_mean X s m).1.sub (integrable_const p)).pos_part

/-- U_n(p) - U_1(p) ≤ U_n(0). -/
lemma call_diff (n k : ℕ) (p : ℝ) : priceCall X s n p - priceCall X s k p ≤ priceCall X s n 0 := by
  have h₁ : max (-p) 0 ≤ priceCall X s k p := by
    refine max_le ?_ (integral_nonneg fun _ => le_max_right _ _)
    have e : ∫ ω, (priceGap X s k ω - p) ∂X.law = -p := by
      rw [integral_sub (gap_mean X s k).1 (integrable_const p), (gap_mean X s k).2]
      simp
    rw [← e]
    exact integral_mono ((gap_mean X s k).1.sub (integrable_const p)) (call_int X s k p)
      fun ω => le_max_left _ _
  have h₂ : priceCall X s n p ≤ priceCall X s n 0 + max (-p) 0 := by
    have e : priceCall X s n 0 + max (-p) 0 =
        ∫ ω, (max (priceGap X s n ω - 0) 0 + max (-p) 0) ∂X.law := by
      rw [integral_add (call_int X s n 0) (integrable_const _)]
      simp [priceCall]
    rw [e]
    refine integral_mono (call_int X s n p) ((call_int X s n 0).add (integrable_const _))
      fun ω => ?_
    refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have a₁ := le_max_left (priceGap X s n ω - 0) 0
    have a₂ := le_max_left (-p) 0
    linarith
  linarith

/-- **The sum over the distances and the prices.** -/
theorem sum_gain {ξ : ℝ} (hξ : 0 < ξ)
    (gain : ∀ m : ℕ, 1 ≤ m → (∀ a : ℤ, 0 ≤ callGain X s m a) ∧ ∀ A : Set ℤ,
      ξ * (X.law.real (canMeet X s m ∩ gapIn X s m A) - 1/8) ≤ X.d * ∑' a : A, callGain X s m a)
    (n : ℕ) (meet : ∀ m : ℕ, 1 ≤ m → m ≤ n → X.law.real {ω | ω ∉ canMeet X s m} ≤ 1/4) :
    ξ * n ≤ 76 * (X.fluct s 0 * (1 + 2 * X.fluct s 0)) := by
  have hd := scale_pos X
  have hd1 : X.d ≤ 1 := Real.sqrt_le_one.mpr X.α.2.2
  set R := ∫ ω, |priceGap X s (n+1) ω| ∂X.law with hR
  have hR0 : 0 ≤ R := integral_nonneg fun _ => abs_nonneg _
  have hRL : R ≤ 2 * X.fluct s 0 := gap_fluct X s (n+1)
  -- the moments increase
  have mono : ∀ j : ℕ, ∀ k : ℕ, 1 ≤ k → priceCall X s k 0 ≤ priceCall X s (k+j) 0 := by
    intro j
    induction j with
    | zero => exact fun k _ => le_rfl
    | succ j ih =>
      intro k hk
      have h := (gain (k+j) (by omega)).1 0
      unfold callGain at h
      rw [Int.cast_zero, mul_zero] at h
      have := ih k hk
      rw [← add_assoc]
      linarith
  have small : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∫ ω, |priceGap X s m ω| ∂X.law ≤ R := by
    intro m hm hmn
    rw [hR, gap_moment, gap_moment]
    have h := mono (n+1-m) m hm
    rw [show m + (n+1-m) = n+1 by omega] at h
    linarith
  set r := 8 * (1 + R) with hr
  have hr0 : 0 < r := by positivity
  let N : ℤ := ⌈r / X.d⌉
  let A : Finset ℤ := Finset.Icc (-N) N
  have hN : r / X.d ≤ N := Int.le_ceil _
  have hN0 : 0 ≤ N := Int.ceil_nonneg (by positivity)
  have card : X.d * (A.card : ℝ) ≤ 2 * r + 3 := by
    have h₁ : (N:ℝ) < r / X.d + 1 := Int.ceil_lt_add_one _
    have h₂ : (A.card : ℝ) = 2 * N + 1 := by
      have : (A.card : ℤ) = 2 * N + 1 := by
        rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
      exact_mod_cast this
    have h₃ : X.d * (r / X.d) = r := mul_div_cancel₀ r hd.ne'
    rw [h₂]
    nlinarith
  -- one distance
  have one : ∀ m : ℕ, 1 ≤ m → m ≤ n → ξ / 2 ≤ X.d * ∑ a ∈ A, callGain X s m a := by
    intro m hm hmn
    have g := (gain m hm).2 (A : Set ℤ)
    rw [Finset.tsum_subtype' A (callGain X s m)] at g
    refine le_trans ?_ g
    have tail : X.law.real {ω | r < |priceGap X s m ω|} ≤ 1/8 :=
      absolute_tail (gap_mean X s m).1 hr0 ((small m hm hmn).trans (by rw [hr]; linarith))
    have cover : ∀ᵐ ω ∂X.law, ω ∈ (univ : Set S) → ω ∈ (canMeet X s m ∩ gapIn X s m A) ∪
        ({ω | ω ∉ canMeet X s m} ∪ {ω | r < |priceGap X s m ω|}) := by
      filter_upwards [integer_diff X.clocks (X.physical s) m] with ω ⟨a,ha⟩ _
      by_cases h₁ : ω ∈ canMeet X s m
      · by_cases h₂ : r < |priceGap X s m ω|
        · exact Or.inr (Or.inr h₂)
        · refine Or.inl ⟨h₁,a,?_,by rw [gap_score, ha]⟩
          have h₃ : |(a:ℝ)| ≤ N := by
            refine le_trans ?_ hN
            rw [le_div_iff₀ hd]
            rw [gap_score, ha, abs_mul, abs_of_pos hd] at h₂
            linarith
          obtain ⟨h₄,h₅⟩ := abs_le.1 h₃
          exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by exact_mod_cast h₄,by exact_mod_cast h₅⟩)
      · exact Or.inr (Or.inl h₁)
    have h := (real_event_le cover).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
    rw [probReal_univ] at h
    have := meet m hm hmn
    nlinarith
  -- the telescoping sum
  have tele : ∀ a : ℤ, ∑ j ∈ Finset.range n, callGain X s (j+1) a ≤ R := by
    intro a
    have e := Finset.sum_range_sub (fun j => priceCall X s (j+1) (X.d*a)) n
    have h := call_diff X s (n+1) 1 (X.d*a)
    have h₀ : priceCall X s (n+1) 0 ≤ R := by
      have := gap_moment X s (n+1)
      have p : 0 ≤ priceCall X s (n+1) 0 := integral_nonneg fun _ => le_max_right _ _
      rw [hR]; linarith
    unfold callGain
    rw [e]
    exact h.trans h₀
  have total : ξ / 2 * n ≤ (2 * r + 3) * R := by
    calc ξ / 2 * n = ∑ _j ∈ Finset.range n, ξ / 2 := by simp [mul_comm]
      _ ≤ ∑ j ∈ Finset.range n, X.d * ∑ a ∈ A, callGain X s (j+1) a :=
        Finset.sum_le_sum fun j hj => one (j+1) (by omega) (by
          have := Finset.mem_range.1 hj; omega)
      _ = X.d * ∑ a ∈ A, ∑ j ∈ Finset.range n, callGain X s (j+1) a := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ X.d * ∑ _a ∈ A, R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => tele a) hd.le
      _ = X.d * A.card * R := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right card hR0
  have hL : 0 ≤ X.fluct s 0 := integral_nonneg fun _ => abs_nonneg _
  rw [hr] at total
  nlinarith [mul_le_mul hRL hRL hR0 (by positivity : 0 ≤ 2 * X.fluct s 0)]

/-- **E:uniform-first** from the gain for sets of prices. -/
theorem first_of_gain (hG : UniformSetGain.{v}) : UniformFirst.{v} := by
  obtain ⟨ξ,hξ,gain⟩ := hG (1/8) (by norm_num)
  obtain ⟨c,hc,meet⟩ := meet_half.{v}
  -- a lower bound of the fourth power
  let p := min (ξ * c / 304) (c ^ 2 / 4)
  have hp : 0 < p := lt_min (by positivity) (by positivity)
  have four : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s : ℝ), 2 ≤ s →
      p * s ≤ (1 + X.fluct s 0) ^ 4 := by
    intro S _ X s hs
    have hL : 0 ≤ X.fluct s 0 := integral_nonneg fun _ => abs_nonneg _
    set L := X.fluct s 0
    have hs0 : 0 < s := by linarith
    have hα : (X.α : ℝ) ≤ s := X.α.2.2.trans (by linarith)
    have hw : 0 < (1 + L) ^ 2 := by positivity
    let n := ⌊c * s / (1 + L) ^ 2⌋₊
    have hx0 : 0 ≤ c * s / (1 + L) ^ 2 := by positivity
    rcases le_or_gt 1 (c * s / (1 + L) ^ 2) with h | h
    · have h₁ : (n:ℝ) ≤ c * s / (1 + L) ^ 2 := Nat.floor_le hx0
      have h₂ : c * s / (1 + L) ^ 2 < n + 1 := Nat.lt_floor_add_one _
      have h₃ : (1:ℝ) ≤ n := by exact_mod_cast (Nat.one_le_floor_iff _).2 h
      have g := sum_gain X s hξ (fun m hm => ⟨(gain S X s hα m hm).1,(gain S X s hα m hm).2.2⟩) n
        fun m hm hmn => meet S X s hs m hm (by
          rw [← le_div_iff₀ hw]
          exact (Nat.cast_le.2 hmn).trans h₁)
      have h₄ : ξ * (c * s / (1 + L) ^ 2) ≤ 2 * (ξ * n) := by nlinarith
      have h₅ : ξ * (c * s / (1 + L) ^ 2) ≤ 304 * (1 + L) ^ 2 := by
        have : L * (1 + 2 * L) ≤ 2 * (1 + L) ^ 2 := by nlinarith
        change ξ * n ≤ 76 * (L * (1 + 2 * L)) at g
        linarith
      have h₆ : ξ * c * s ≤ 304 * (1 + L) ^ 4 := by
        have h₇ := mul_le_mul_of_nonneg_right h₅ hw.le
        have e : ξ * (c * s / (1 + L) ^ 2) * (1 + L) ^ 2 = ξ * c * s := by field_simp
        rw [e] at h₇
        calc ξ * c * s ≤ 304 * (1 + L) ^ 2 * (1 + L) ^ 2 := h₇
          _ = _ := by ring
      calc p * s ≤ ξ * c / 304 * s := by gcongr; exact min_le_left _ _
        _ ≤ (1 + L) ^ 4 := by nlinarith [pow_pos (by linarith : 0 < 1 + L) 4]
    · rw [div_lt_one hw] at h
      calc p * s ≤ c ^ 2 / 4 * s := by gcongr; exact min_le_right _ _
        _ ≤ (c * s) ^ 2 := by nlinarith [sq_nonneg c, mul_pos (pow_pos hc 2) hs0]
        _ ≤ ((1 + L) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h.le 2
        _ = _ := by ring
  refine ⟨p ^ ((1:ℝ)/4) / 2,max 2 (16 / p),by positivity,
    le_trans (by norm_num) (le_max_left _ _),?_⟩
  intro S _ X s hs
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hps : 16 ≤ p * s := by
    have := (le_max_right _ _).trans hs
    rw [div_le_iff₀ hp] at this
    linarith
  have hL : 0 ≤ X.fluct s 0 := integral_nonneg fun _ => abs_nonneg _
  have root : ∀ x : ℝ, 0 ≤ x → (x ^ 4) ^ ((1:ℝ)/4) = x := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have h₁ : (p * s) ^ ((1:ℝ)/4) ≤ 1 + X.fluct s 0 := by
    rw [← root (1 + X.fluct s 0) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) (four S X s hs2) (by norm_num)
  have h₂ : 2 ≤ (p * s) ^ ((1:ℝ)/4) := by
    rw [← root 2 (by norm_num)]
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have h₃ : (p * s) ^ ((1:ℝ)/4) = p ^ ((1:ℝ)/4) * s ^ ((1:ℝ)/4) :=
    Real.mul_rpow hp.le hs0.le
  rw [h₃] at h₁ h₂
  linarith

end TetrominoDeposition.Mix.Lower
