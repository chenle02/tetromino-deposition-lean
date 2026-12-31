/-
Le Chen. The average of squares of a list whose distant entries are independent. Book, Chapter
16.
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Gaussian.SquaresProof

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

lemma centered {W : Ω → ℝ} (h : MemLp W 2 Q) :
    (∫ ω, (W ω - ∫ z, W z ∂Q) ^ 2 ∂Q) = (∫ ω, W ω ^ 2 ∂Q) - (∫ ω, W ω ∂Q) ^ 2 := by
  set c := ∫ z, W z ∂Q with hc
  have i1 : Integrable W Q := h.integrable (by norm_num)
  have e : ∀ ω, (W ω - c) ^ 2 = W ω ^ 2 - (2 * c * W ω - c ^ 2) := fun ω => by ring
  simp only [e]
  have i2 : Integrable (fun ω => 2 * c * W ω - c ^ 2) Q :=
    (i1.const_mul _).sub (integrable_const _)
  rw [integral_sub h.integrable_sq i2,
    integral_sub (i1.const_mul _) (integrable_const _), integral_const_mul, ← hc,
    integral_const, probReal_univ, one_smul]
  ring

lemma mean_sq_le {W : Ω → ℝ} (h : MemLp W 2 Q) :
    (∫ ω, W ω ∂Q) ^ 2 ≤ ∫ ω, W ω ^ 2 ∂Q := by
  have h1 : 0 ≤ ∫ ω, (W ω - ∫ z, W z ∂Q) ^ 2 ∂Q := integral_nonneg fun ω => sq_nonneg _
  rw [centered h] at h1
  linarith

/-- Few indices lie near a given one. -/
lemma near_count (m i : ℕ) (hm : 1 ≤ m) :
    (((Finset.range m).filter fun j : ℕ => |(i:ℝ) - j| ≤ 3 + Real.sqrt m / 4).card : ℝ) ≤
      8 * Real.sqrt m := by
  have s1 : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  set g := 3 + Real.sqrt m / 4 with hg
  have g0 : 0 ≤ g := by positivity
  have hs : ((Finset.range m).filter fun j : ℕ => |(i:ℝ) - j| ≤ g) ⊆
      Finset.Icc (i - ⌊g⌋₊) (i + ⌊g⌋₊) := by
    intro j hj
    have h := abs_le.mp (Finset.mem_filter.mp hj).2
    have h1 : j - i ≤ ⌊g⌋₊ := Nat.le_floor (by
      rcases le_total i j with hij | hij
      · rw [Nat.cast_sub hij]; linarith
      · rw [Nat.sub_eq_zero_of_le hij]; simpa using g0)
    have h2 : i - j ≤ ⌊g⌋₊ := Nat.le_floor (by
      rcases le_total j i with hij | hij
      · rw [Nat.cast_sub hij]; linarith
      · rw [Nat.sub_eq_zero_of_le hij]; simpa using g0)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h1 := Finset.card_le_card hs
  rw [Nat.card_Icc] at h1
  have h2 : ((Finset.range m).filter fun j : ℕ => |(i:ℝ) - j| ≤ g).card ≤ 2 * ⌊g⌋₊ + 1 := by
    omega
  have h3 : (((Finset.range m).filter fun j : ℕ => |(i:ℝ) - j| ≤ g).card : ℝ) ≤
      2 * ⌊g⌋₊ + 1 := by exact_mod_cast h2
  have h4 := Nat.floor_le g0
  linarith

omit [IsProbabilityMeasure Q] in
/-- The second moment of a sum of centered variables, most pairs of which are independent. -/
lemma sum_second {V : ℕ → Ω → ℝ} {C : ℝ} {m : ℕ} (hC : 0 ≤ C) (hm : 1 ≤ m)
    (hV : ∀ j, MemLp (V j) 2 Q) (h0 : ∀ j, (∫ ω, V j ω ∂Q) = 0)
    (h2 : ∀ j, (∫ ω, V j ω ^ 2 ∂Q) ≤ C)
    (hi : ∀ i j : ℕ, 3 + Real.sqrt m / 4 < |(i:ℝ) - j| → IndepFun (V i) (V j) Q) :
    Integrable (fun ω => (∑ j ∈ Finset.range m, V j ω) ^ 2) Q ∧
      (∫ ω, (∑ j ∈ Finset.range m, V j ω) ^ 2 ∂Q) ≤ 8 * C * m * Real.sqrt m := by
  have ip : ∀ i j, Integrable (fun ω => V i ω * V j ω) Q := fun i j =>
    (hV i).integrable_mul (hV j)
  have e : ∀ ω, (∑ j ∈ Finset.range m, V j ω) ^ 2 =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, V i ω * V j ω := fun ω => by
    rw [sq, Finset.sum_mul_sum]
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ip i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ip i j]
  have hrow : ∀ i ∈ Finset.range m,
      (∫ ω, ∑ j ∈ Finset.range m, V i ω * V j ω ∂Q) ≤ 8 * Real.sqrt m * C := by
    intro i _
    rw [integral_finsetSum _ fun j _ => ip i j]
    have hone : ∀ j ∈ Finset.range m, (∫ ω, V i ω * V j ω ∂Q) ≤
        if |(i:ℝ) - j| ≤ 3 + Real.sqrt m / 4 then C else 0 := by
      intro j _
      split_ifs with h
      · have i2 := ((hV i).integrable_sq.add (hV j).integrable_sq).const_mul (1/2)
        refine (integral_mono (ip i j) i2 fun ω => ?_).trans ?_
        · simp only [Pi.add_apply]
          nlinarith [sq_nonneg (V i ω - V j ω)]
        · rw [integral_const_mul]
          have := integral_add (hV i).integrable_sq (hV j).integrable_sq
          simp only [Pi.add_apply]
          rw [this]
          linarith [h2 i, h2 j]
      · have := (hi i j (not_le.mp h)).integral_fun_mul_eq_mul_integral
          (hV i).aestronglyMeasurable (hV j).aestronglyMeasurable
        rw [this, h0, zero_mul]
    refine (Finset.sum_le_sum hone).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (near_count m i hm) hC
  refine (Finset.sum_le_sum hrow).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The square of an average is at most the average of the squares. -/
lemma average_sq (u : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ((∑ j ∈ Finset.range m, u j) / m) ^ 2 ≤ (∑ j ∈ Finset.range m, u j ^ 2) / m := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.range m) (f := u)
  rw [Finset.card_range] at h
  rw [div_pow, div_le_div_iff₀ (by positivity) m0]
  nlinarith

/-- The average of the squares of Z is near D in second norm. -/
lemma average_bound {Z Y : ℕ → Ω → ℝ} {D a b C : ℝ} {m : ℕ} (hm : 1 ≤ m) (hC : 0 ≤ C)
    (hZ : ∀ j, Integrable (fun ω => Z j ω ^ 2) Q) (hb : ∀ j, |(∫ ω, Z j ω ^ 2 ∂Q) - D| ≤ b)
    (mY : ∀ j, AEMeasurable (Y j) Q)
    (hU : ∀ j, MemLp (fun ω => Z j ω ^ 2 - Y j ω ^ 2) 2 Q ∧
      (∫ ω, (Z j ω ^ 2 - Y j ω ^ 2) ^ 2 ∂Q) ≤ a)
    (hY : ∀ j, Integrable (fun ω => Y j ω ^ 4) Q ∧ (∫ ω, Y j ω ^ 4 ∂Q) ≤ C)
    (hi : ∀ i j : ℕ, 3 + Real.sqrt m / 4 < |(i:ℝ) - j| → IndepFun (Y i) (Y j) Q) :
    Integrable (fun ω => ((∑ j ∈ Finset.range m, Z j ω ^ 2) / m - D) ^ 2) Q ∧
      (∫ ω, ((∑ j ∈ Finset.range m, Z j ω ^ 2) / m - D) ^ 2 ∂Q) ≤
        9 * a + 24 * C / Real.sqrt m + 6 * b ^ 2 := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have s0 := Real.sqrt_pos.mpr m0
  have hY2 : ∀ j, MemLp (fun ω => Y j ω ^ 2) 2 Q := fun j =>
    (memLp_two_iff_integrable_sq ((mY j).pow_const 2).aestronglyMeasurable).mpr
      ((hY j).1.congr (Filter.Eventually.of_forall fun ω => by ring))
  have iY2 : ∀ j, Integrable (fun ω => Y j ω ^ 2) Q := fun j => (hY2 j).integrable (by norm_num)
  let c := fun j => ∫ ω, Y j ω ^ 2 ∂Q
  let U := fun j ω => Z j ω ^ 2 - Y j ω ^ 2
  let V := fun j ω => Y j ω ^ 2 - c j
  have hV : ∀ j, MemLp (V j) 2 Q := fun j => (hY2 j).sub (memLp_const (c j))
  have V0 : ∀ j, (∫ ω, V j ω ∂Q) = 0 := fun j => by
    simp only [V]
    rw [integral_sub (iY2 j) (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have V2 : ∀ j, (∫ ω, V j ω ^ 2 ∂Q) ≤ C := fun j => by
    refine (centered (hY2 j)).trans_le ?_
    have : (∫ ω, (Y j ω ^ 2) ^ 2 ∂Q) = ∫ ω, Y j ω ^ 4 ∂Q :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
    rw [this]
    linarith [(hY j).2, sq_nonneg (∫ ω, Y j ω ^ 2 ∂Q)]
  have Vi : ∀ i j : ℕ, 3 + Real.sqrt m / 4 < |(i:ℝ) - j| → IndepFun (V i) (V j) Q :=
    fun i j h => (hi i j h).comp (φ := fun y : ℝ => y ^ 2 - c i) (ψ := fun y : ℝ => y ^ 2 - c j)
      (by fun_prop) (by fun_prop)
  obtain ⟨iS, hS⟩ := sum_second hC hm hV V0 V2 Vi
  have iU : ∀ j, Integrable (fun ω => U j ω ^ 2) Q := fun j => (hU j).1.integrable_sq
  -- the bias
  set t := (∑ j ∈ Finset.range m, c j) / m - D with ht
  have ht2 : t ^ 2 ≤ 2 * a + 2 * b ^ 2 := by
    have e : t = (∑ j ∈ Finset.range m, (c j - D)) / m := by
      rw [ht, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    rw [e]
    refine (average_sq _ hm).trans ?_
    rw [div_le_iff₀ m0]
    have hone : ∀ j ∈ Finset.range m, (c j - D) ^ 2 ≤ 2 * a + 2 * b ^ 2 := fun j _ => by
      have h1 : (∫ ω, U j ω ∂Q) = (∫ ω, Z j ω ^ 2 ∂Q) - c j := integral_sub (hZ j) (iY2 j)
      have h2 := (mean_sq_le (hU j).1).trans (hU j).2
      change (∫ ω, U j ω ∂Q) ^ 2 ≤ a at h2
      rw [h1] at h2
      have h3 : ((∫ ω, Z j ω ^ 2 ∂Q) - D) ^ 2 ≤ b ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb j) 2
      nlinarith [sq_nonneg (((∫ ω, Z j ω ^ 2 ∂Q) - c j) + ((∫ ω, Z j ω ^ 2 ∂Q) - D))]
    refine (Finset.sum_le_sum hone).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  let R := fun ω => 3 * ((∑ j ∈ Finset.range m, U j ω ^ 2) / m +
    ((∑ j ∈ Finset.range m, V j ω) ^ 2 / m ^ 2 + t ^ 2))
  have i1 : Integrable (fun ω => (∑ j ∈ Finset.range m, U j ω ^ 2) / m) Q :=
    (integrable_finsetSum _ fun j _ => iU j).div_const _
  have i2 : Integrable (fun ω => (∑ j ∈ Finset.range m, V j ω) ^ 2 / (m:ℝ) ^ 2) Q :=
    iS.div_const _
  have i3 : Integrable (fun ω => (∑ j ∈ Finset.range m, V j ω) ^ 2 / (m:ℝ) ^ 2 + t ^ 2) Q :=
    i2.add (integrable_const _)
  have iR : Integrable R Q := (i1.add i3).const_mul 3
  have hle : ∀ ω, ((∑ j ∈ Finset.range m, Z j ω ^ 2) / m - D) ^ 2 ≤ R ω := fun ω => by
    have e : (∑ j ∈ Finset.range m, Z j ω ^ 2) / m - D =
        (∑ j ∈ Finset.range m, U j ω) / m + (∑ j ∈ Finset.range m, V j ω) / m + t := by
      simp only [U, V, ht, Finset.sum_sub_distrib]; ring
    have h1 := average_sq (fun j => U j ω) hm
    rw [e]
    simp only [R]
    rw [← div_pow]
    set p := (∑ j ∈ Finset.range m, U j ω) / m
    set q := (∑ j ∈ Finset.range m, V j ω) / m
    nlinarith [sq_nonneg (p - q), sq_nonneg (q - t), sq_nonneg (p - t)]
  have iL : Integrable (fun ω => ((∑ j ∈ Finset.range m, Z j ω ^ 2) / m - D) ^ 2) Q := by
    refine iR.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((((integrable_finsetSum _ fun j _ => hZ j).div_const (m:ℝ)).sub
        (integrable_const D)).aestronglyMeasurable.pow 2)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω
  refine ⟨iL, (integral_mono iL iR hle).trans ?_⟩
  have eR : (∫ ω, R ω ∂Q) = 3 * ((∑ j ∈ Finset.range m, ∫ ω, U j ω ^ 2 ∂Q) / m +
      ((∫ ω, (∑ j ∈ Finset.range m, V j ω) ^ 2 ∂Q) / m ^ 2 + t ^ 2)) := by
    simp only [R]
    rw [integral_const_mul, integral_add i1 i3, integral_add i2 (integrable_const _),
      integral_div, integral_div, integral_finsetSum _ fun j _ => iU j, integral_const,
      probReal_univ, one_smul]
  rw [eR]
  have h1 : (∑ j ∈ Finset.range m, ∫ ω, U j ω ^ 2 ∂Q) / m ≤ a := by
    rw [div_le_iff₀ m0]
    refine (Finset.sum_le_sum fun j _ => (hU j).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have h2 : (∫ ω, (∑ j ∈ Finset.range m, V j ω) ^ 2 ∂Q) / (m:ℝ) ^ 2 ≤ 8 * C / Real.sqrt m := by
    rw [div_le_div_iff₀ (by positivity) s0]
    refine (mul_le_mul_of_nonneg_right hS s0.le).trans_eq ?_
    linear_combination (8 * C * m) * Real.mul_self_sqrt m0.le
  have h3 : 24 * C / Real.sqrt m = 3 * (8 * C / Real.sqrt m) := by ring
  rw [h3]
  linarith

end TetrominoDeposition.Gaussian.SquaresProof
