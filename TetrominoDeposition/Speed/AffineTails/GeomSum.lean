/-
Le Chen. Unit (iii) AffineTails: geometric sum over integer box indices `i ∈ ℤ`
of `C * exp(-(c₁ A + c₂ |i|))` bounded by an explicit constant times `exp(-(c₁ A))`,
independently of the number of boxes. Used to sum per-box tail bounds without
a factor proportional to `D`.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Speed.AffineTails

lemma exp_pow_eq (x : ℝ) (n : ℕ) : (Real.exp x) ^ n = Real.exp (x * (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, Real.exp_add]

lemma int_natAbs_cast_real (i : ℤ) : ((i.natAbs : ℕ) : ℝ) = |(i : ℝ)| := by
  by_cases h : 0 ≤ i
  · rw [abs_of_nonneg (by exact_mod_cast h)]
    have hn : (i.natAbs : ℤ) = i := by omega
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) hn
    simpa using hcast
  · rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge h))]
    have hn : (i.natAbs : ℤ) = -i := by omega
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) hn
    simpa using hcast

lemma sum_int_abs_le_two_sum_range {g : ℕ → ℝ} (hg : ∀ n : ℕ, 0 ≤ g n)
    (s : Finset ℤ) {M : ℕ} (hM : ∀ i ∈ s, i.natAbs ≤ M) :
    ∑ i ∈ s, g i.natAbs ≤ 2 * ∑ n ∈ Finset.range (M + 1), g n := by
  classical
  have hinj_pos : Set.InjOn Int.natAbs (↑(s.filter (fun i : ℤ => 0 ≤ i)) : Set ℤ) := by
    intro i hi j hj hij
    have h1 : (0 : ℤ) ≤ i := (Finset.mem_filter.mp hi).2
    have h2 : (0 : ℤ) ≤ j := (Finset.mem_filter.mp hj).2
    omega
  have hinj_neg : Set.InjOn (fun i : ℤ => (-i).natAbs)
      (↑(s.filter (fun i : ℤ => ¬ (0 ≤ i))) : Set ℤ) := by
    intro i hi j hj hij
    have h1 : i < 0 := lt_of_not_ge (Finset.mem_filter.mp hi).2
    have h2 : j < 0 := lt_of_not_ge (Finset.mem_filter.mp hj).2
    change (-i).natAbs = (-j).natAbs at hij
    omega
  have hpos_le : ∑ i ∈ s.filter (fun i : ℤ => 0 ≤ i), g i.natAbs ≤
      ∑ n ∈ Finset.range (M + 1), g n := by
    rw [← Finset.sum_image hinj_pos]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hg n)
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range]
    have hM' := hM i (Finset.mem_of_mem_filter i hi)
    omega
  have hneg_eq : ∑ i ∈ s.filter (fun i : ℤ => ¬ (0 ≤ i)), g i.natAbs =
      ∑ i ∈ s.filter (fun i : ℤ => ¬ (0 ≤ i)), g ((-i).natAbs) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hlt : i < 0 := lt_of_not_ge (Finset.mem_filter.mp hi).2
    have hn : i.natAbs = (-i).natAbs := by omega
    rw [hn]
  have hneg_le : ∑ i ∈ s.filter (fun i : ℤ => ¬ (0 ≤ i)), g i.natAbs ≤
      ∑ n ∈ Finset.range (M + 1), g n := by
    rw [hneg_eq, ← Finset.sum_image hinj_neg]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hg n)
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range]
    have hM' := hM i (Finset.mem_of_mem_filter i hi)
    have hlt : i < 0 := lt_of_not_ge (Finset.mem_filter.mp hi).2
    have heq : (-i).natAbs = i.natAbs := by omega
    omega
  have heq : ∑ i ∈ s, g i.natAbs =
      (∑ i ∈ s.filter (fun i : ℤ => 0 ≤ i), g i.natAbs) +
      (∑ i ∈ s.filter (fun i : ℤ => ¬ (0 ≤ i)), g i.natAbs) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i : ℤ => 0 ≤ i)]
  rw [heq]
  linarith

lemma sum_range_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), q ^ n ≤ (1 - q)⁻¹ := by
  have hsum := summable_geometric_of_lt_one hq0 hq1
  have hle := hsum.sum_le_tsum (Finset.range (M + 1)) (fun n _ => pow_nonneg hq0 n)
  rwa [tsum_geometric_of_lt_one hq0 hq1] at hle

/-- Explicit bound for `∑' i : ℤ, C * exp(-(c₁ A + c₂ |i|))`. -/
lemma tsum_C_exp_neg_add_abs_le {C c₁ c₂ A : ℝ} (hC : 0 ≤ C) (hc₂ : 0 < c₂) :
    ∑' i : ℤ, C * Real.exp (-(c₁ * A + c₂ * |(i : ℝ)|)) ≤
      (2 * C / (1 - Real.exp (-c₂))) * Real.exp (-(c₁ * A)) := by
  have hq0 : (0 : ℝ) ≤ Real.exp (-c₂) := (Real.exp_pos _).le
  have hq1 : Real.exp (-c₂) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set q : ℝ := Real.exp (-c₂) with hq_def
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hR0 : (0 : ℝ) ≤ (2 * C / (1 - q)) * Real.exp (-(c₁ * A)) := by
    apply mul_nonneg
    · apply div_nonneg (mul_nonneg (by norm_num) hC)
      linarith
    · exact (Real.exp_pos _).le
  apply tsum_le_of_sum_le' hR0
  intro s
  have hM : ∀ i ∈ s, i.natAbs ≤ s.sup Int.natAbs := by
    intro i hi
    exact Finset.le_sup (f := Int.natAbs) hi
  have hpt : ∀ i : ℤ, C * Real.exp (-(c₁ * A + c₂ * |(i : ℝ)|)) =
      (C * Real.exp (-(c₁ * A))) * q ^ i.natAbs := by
    intro i
    calc C * Real.exp (-(c₁ * A + c₂ * |(i : ℝ)|))
        = (C * Real.exp (-(c₁ * A))) * Real.exp (-c₂ * |(i : ℝ)|) := by
          have he : -(c₁ * A + c₂ * |(i : ℝ)|) = -(c₁ * A) + (-c₂ * |(i : ℝ)|) := by ring
          rw [he, Real.exp_add]
          ring
      _ = (C * Real.exp (-(c₁ * A))) * q ^ i.natAbs := by
          rw [hq_def, exp_pow_eq, int_natAbs_cast_real]
  have hsum_le : ∑ i ∈ s, C * Real.exp (-(c₁ * A + c₂ * |(i : ℝ)|)) ≤
      (C * Real.exp (-(c₁ * A))) * (2 * (1 - q)⁻¹) := by
    calc ∑ i ∈ s, C * Real.exp (-(c₁ * A + c₂ * |(i : ℝ)|))
        = ∑ i ∈ s, (C * Real.exp (-(c₁ * A))) * q ^ i.natAbs :=
          Finset.sum_congr rfl (fun i _ => hpt i)
      _ = (C * Real.exp (-(c₁ * A))) * ∑ i ∈ s, q ^ i.natAbs := by rw [← Finset.mul_sum]
      _ ≤ (C * Real.exp (-(c₁ * A))) * (2 * ∑ n ∈ Finset.range (s.sup Int.natAbs + 1), q ^ n) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_int_abs_le_two_sum_range (fun n => pow_nonneg hq0 n) s hM
      _ ≤ (C * Real.exp (-(c₁ * A))) * (2 * (1 - q)⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact sum_range_geom_le hq0 hq1 _
  have heq : (C * Real.exp (-(c₁ * A))) * (2 * (1 - q)⁻¹) =
      (2 * C / (1 - q)) * Real.exp (-(c₁ * A)) := by
    rw [div_eq_mul_inv]
    ring
  linarith

end TetrominoDeposition.Speed.AffineTails
