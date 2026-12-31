/-
Le Chen. Arithmetic for the range cover: dyadic levels, their number, and a power of the
radius absorbed by the exponent (Chapter 15, Book).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.RangeNumbers

/-- The dyadic level of the j-th test: the least e with K A^j ≤ 2^e. -/
lemma exists_level {K A : ℝ} (hK : 1 < K) (hA : 1 < A) :
    ∃ lev : ℕ → ℕ, ∀ j, K * A^j ≤ (2:ℝ)^(lev j) ∧ (2:ℝ)^(lev j) < 2 * (K * A^j) := by
  classical
  have ex : ∀ j : ℕ, ∃ e : ℕ, K * A^j ≤ (2:ℝ)^e := fun j =>
    (pow_unbounded_of_one_lt _ (by norm_num : (1:ℝ) < 2)).imp fun _ h => h.le
  refine ⟨fun j => Nat.find (ex j), fun j => ⟨Nat.find_spec (ex j), ?_⟩⟩
  have h1 : 1 < K * A^j := by nlinarith [one_le_pow₀ hA.le (n := j)]
  have h0 : Nat.find (ex j) ≠ 0 := by
    intro h
    have := Nat.find_spec (ex j)
    rw [h, pow_zero] at this; linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have := not_le.1 (Nat.find_min (ex j) (m := m) (by omega))
  show (2:ℝ)^(Nat.find (ex j)) < 2 * (K * A^j)
  rw [hm, pow_succ]; linarith

/-- Levels with A^j ≤ X number at most 1 + X/(A-1). -/
lemma level_lt {A X : ℝ} (hA : 1 < A) {j : ℕ} (h : A^j ≤ X) :
    j < ⌊X / (A-1)⌋₊ + 1 := by
  have hA' : 0 < A - 1 := by linarith
  have b := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ A - 1) j
  rw [add_sub_cancel] at b
  refine Nat.lt_succ_of_le (Nat.le_floor ?_)
  rw [le_div_iff₀ hA']; linarith

/-- One term of the cover at level j, with R = 2^e ρ. -/
lemma term_le {A C c K om D : ℝ} (hA : 1 < A) (hC : 0 < C) (hc : 0 < c) (hK : 1 ≤ K)
    (hom : 0 < om) {n ρ e j : ℕ} (hρ : 1 ≤ ρ) (hn : n ≤ ρ)
    (h1 : K * A^j ≤ (2:ℝ)^e) (h2 : (2:ℝ)^e < 2 * (K * A^j)) :
    C * (1 + ((n:ℝ)+ρ) * A^j)^C *
        Real.exp (-(c * (1:ℝ)^D * (((n:ℝ)+ρ) * A^j) * A^(-((j:ℝ)*om)))) ≤
      C * (1 + 2 * ((2:ℝ)^e * ρ))^C * Real.exp (-(c/(2*K) * ((2:ℝ)^e * ρ)^(1-om))) := by
  have hA0 : 0 < A := by linarith
  have hr : (1:ℝ) ≤ ρ := by exact_mod_cast hρ
  have hnr : (n:ℝ) ≤ ρ := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
  have hp : 0 < A^j := pow_pos hA0 j
  have hK0 : 0 < K := by linarith
  have hAe : A^j ≤ (2:ℝ)^e := by nlinarith
  set R : ℝ := (2:ℝ)^e * ρ with hR
  have hR0 : 0 < R := by positivity
  have hAR : A^j ≤ R := hAe.trans (le_mul_of_one_le_right (by positivity) hr)
  have hSu : ((n:ℝ)+ρ) * A^j ≤ 2 * R := by
    calc ((n:ℝ)+ρ) * A^j ≤ (2*ρ) * (2:ℝ)^e := by gcongr; linarith
      _ = 2 * R := by rw [hR]; ring
  have hSl : R / (2*K) ≤ ((n:ℝ)+ρ) * A^j := by
    rw [div_le_iff₀ (by positivity)]
    calc R ≤ 2 * (K * A^j) * ρ := by rw [hR]; gcongr
      _ = ρ * A^j * (2*K) := by ring
      _ ≤ _ := by gcongr; linarith
  have hpw : R^(-om) ≤ A^(-((j:ℝ)*om)) := by
    have e : A^(-((j:ℝ)*om)) = (A^j)^(-om) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; congr 1; ring
    rw [e]; exact Real.rpow_le_rpow_of_nonpos hp hAR (by linarith)
  have hmain : c/(2*K) * R^(1-om) ≤
      c * (1:ℝ)^D * (((n:ℝ)+ρ) * A^j) * A^(-((j:ℝ)*om)) := by
    have e : R^(1-om) = R * R^(-om) := by
      rw [sub_eq_add_neg, Real.rpow_add hR0, Real.rpow_one]
    rw [e, Real.one_rpow, mul_one]
    calc c/(2*K) * (R * R^(-om)) = c * (R/(2*K)) * R^(-om) := by ring
      _ ≤ _ := by gcongr
  gcongr

/-- A power of R is absorbed by half of the exponent. -/
lemma absorb {k s q : ℝ} (hk : 0 < k) (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 1 ≤ R →
      R^q * Real.exp (-(k * R^s)) ≤ M * Real.exp (-(k/2 * R^s)) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (q/s)
  refine ⟨m.factorial * (2/k)^m, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hy : 0 < R^s := Real.rpow_pos_of_pos hR0 s
  have h1 : R^q ≤ (R^s)^m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    exact Real.rpow_le_rpow_of_exponent_le hR (by rw [div_le_iff₀ hs] at hm; linarith)
  have h := Real.pow_div_factorial_le_exp (x := k*R^s/2) (by positivity) m
  have hf : (0:ℝ) < m.factorial := by positivity
  rw [div_le_iff₀ hf] at h
  have h2 : (R^s)^m = (2/k)^m * (k*R^s/2)^m := by
    rw [← mul_pow]; congr 1; field_simp
  have h3 : Real.exp (-(k*R^s)) = Real.exp (-(k/2*R^s)) * Real.exp (-(k*R^s/2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (k*R^s/2) * Real.exp (-(k*R^s/2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc R^q * Real.exp (-(k*R^s)) ≤ (R^s)^m * Real.exp (-(k*R^s)) := by gcongr
    _ = (2/k)^m * (k*R^s/2)^m * (Real.exp (-(k/2*R^s)) * Real.exp (-(k*R^s/2))) := by rw [h2, h3]
    _ ≤ (2/k)^m * (Real.exp (k*R^s/2) * m.factorial) *
        (Real.exp (-(k/2*R^s)) * Real.exp (-(k*R^s/2))) := by gcongr
    _ = (2/k)^m * m.factorial * Real.exp (-(k/2*R^s)) *
        (Real.exp (k*R^s/2) * Real.exp (-(k*R^s/2))) := by ring
    _ = _ := by rw [h4]; ring

/-- The whole count: ρ distances, two sides, at most 1 + 2^e/(A-1) levels. -/
lemma total {A C c K om : ℝ} (hA : 1 < A) (hC : 0 < C) (hc : 0 < c) (hK : 1 ≤ K)
    (hom1 : om < 1) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ ρ e : ℕ, 1 ≤ ρ →
      (ρ:ℝ) * (((⌊(2:ℝ)^e / (A-1)⌋₊ + 1 : ℕ) : ℝ) *
        (2 * (C * (1 + 2 * ((2:ℝ)^e * ρ))^C *
          Real.exp (-(c/(2*K) * ((2:ℝ)^e * ρ)^(1-om)))))) ≤
      C' * Real.exp (-(c' * ((2:ℝ)^e * ρ)^(1-om))) := by
  have hA' : 0 < A - 1 := by linarith
  have hk : 0 < c/(2*K) := by positivity
  obtain ⟨M, hM, H⟩ := absorb (q := 2 + C) hk (by linarith : 0 < 1 - om)
  refine ⟨(1/(A-1) + 1) * (2 * (C * 3^C)) * M, c/(2*K)/2, by positivity, by positivity, ?_⟩
  intro ρ e hρ
  have hr : (1:ℝ) ≤ ρ := by exact_mod_cast hρ
  have h2 : (1:ℝ) ≤ (2:ℝ)^e := one_le_pow₀ (by norm_num)
  set R : ℝ := (2:ℝ)^e * ρ with hR
  have hρR : (ρ:ℝ) ≤ R := le_mul_of_one_le_left (by linarith) h2
  have heR : (2:ℝ)^e ≤ R := le_mul_of_one_le_right (by linarith) hr
  have hR1 : 1 ≤ R := hr.trans hρR
  have hR0 : 0 < R := by linarith
  have hcount : ((⌊(2:ℝ)^e / (A-1)⌋₊ + 1 : ℕ) : ℝ) ≤ (1/(A-1) + 1) * R := by
    push_cast
    have := Nat.floor_le (by positivity : 0 ≤ (2:ℝ)^e / (A-1))
    calc _ ≤ (2:ℝ)^e / (A-1) + 1 := by linarith
      _ ≤ R / (A-1) + R := by gcongr
      _ = _ := by ring
  have hpow : (1 + 2*R)^C ≤ 3^C * R^C := by
    rw [← Real.mul_rpow (by norm_num) hR0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hC.le
  have hRR : R * R * R^C = R^(2+C) := by
    rw [Real.rpow_add hR0, Real.rpow_two]; ring
  set E := Real.exp (-(c/(2*K) * R^(1-om)))
  calc _ ≤ R * ((1/(A-1) + 1) * R * (2 * (C * (3^C * R^C) * E))) := by gcongr
    _ = (1/(A-1) + 1) * (2 * (C * 3^C)) * (R * R * R^C * E) := by ring
    _ ≤ (1/(A-1) + 1) * (2 * (C * 3^C)) * (M * Real.exp (-(c/(2*K)/2 * R^(1-om)))) := by
        rw [hRR]; exact mul_le_mul_of_nonneg_left (H R hR1) (by positivity)
    _ = _ := by ring

end TetrominoDeposition.Cell.RangeNumbers
