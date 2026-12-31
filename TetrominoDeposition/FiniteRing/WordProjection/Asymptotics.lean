/-
Le Chen. L:word-projection. Book, Chapter 7. Fixed-count block sizes, frequent small
increments and passage to the rate.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjectionTarget
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Test

/-- Keep the last rising factor to cancel the block length. -/
lemma enough {L m : ℕ} [NeZero L] (hm : 0 < m) :
    tau ^ (m - 1) / (m.factorial : ℝ) / L ≤
      ((Nat.choose (L / 1024 + m) m : ℝ) * (1 / (L : ℝ)) ^ m) /
        ((L / 1024 + m : ℕ) : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let n := L / 1024
  let k := n + r.succ
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (by dsimp [k]; omega)
  have hf : 0 < (r.succ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn : tau ≤ ((n + 1 : ℕ) : ℝ) * (1 / (L : ℝ)) := by
    rw [tau, mul_one_div, div_le_div_iff₀ (by norm_num) hL, one_mul]
    exact_mod_cast (show L ≤ (n + 1) * 1024 by dsimp [n]; omega)
  have bound : (k : ℝ) * ((n + 1 : ℕ) : ℝ) ^ r ≤
      (r.succ.factorial : ℝ) * (k.choose r.succ : ℝ) := by
    have h : k * (n + 1) ^ r ≤ r.succ.factorial * k.choose r.succ := by
      dsimp only [k]
      rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_succ,
        show n + 1 + r = n + r.succ by omega]
      exact Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial _ _)
    exact_mod_cast h
  have cancel (x : ℝ) :
      x * (1 / (L : ℝ)) ^ r.succ * L = x * (1 / (L : ℝ)) ^ r := by
    rw [pow_succ, ← mul_assoc, mul_one_div, div_mul_cancel₀ _ hL.ne']
  rw [show r.succ - 1 = r by omega, le_div_iff₀ hk, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ hL, div_le_iff₀ hf, cancel]
  calc
    tau ^ r * k ≤ (((n + 1 : ℕ) : ℝ) * (1 / (L : ℝ))) ^ r * k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold tau; norm_num) hn r) hk.le
    _ = (k : ℝ) * ((n + 1 : ℕ) : ℝ) ^ r * (1 / (L : ℝ)) ^ r := by rw [mul_pow]; ring
    _ ≤ (r.succ.factorial : ℝ) * (k.choose r.succ : ℝ) * (1 / (L : ℝ)) ^ r :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ = (k.choose r.succ : ℝ) * (1 / (L : ℝ)) ^ r * (r.succ.factorial : ℝ) := by ring

/-- A uniform excess over one third on all late blocks would exceed
the linear envelope, even with an arbitrary additive constant. -/
lemma frequent {L n : ℕ} [NeZero L] {M : ℕ → ℝ} {C : ℝ}
    (hn : n ≤ L / 1024) (hM : ∀ i, M i ≤ C + 96 * Real.exp 1 / L * i) :
    ∃ᶠ i : ℕ in atTop, M (i + n) - M i ≤ 1 / 3 := by
  let R := 96 * Real.exp 1 / (L : ℝ)
  have hr : R * n < 1 / 3 := by
    have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
    have hs : (n : ℝ) * 1024 ≤ L := by exact_mod_cast (show n * 1024 ≤ L by omega)
    have he := mul_le_mul_of_nonneg_right
      (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) (Nat.cast_nonneg (α := ℝ) n)
    unfold R
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
    linarith only [he, hs, hL]
  intro h
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  have grow (j : ℕ) : M a + (j : ℝ) / 3 ≤ M (a + j * n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hd := lt_of_not_ge (ha (a + j * n) (Nat.le_add_right _ _))
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ]
      linarith only [hd, ih]
  obtain ⟨j, hj⟩ := exists_nat_gt ((C + R * a - M a) / (1 / 3 - R * n))
  have hi := (div_lt_iff₀ (sub_pos.mpr hr)).mp hj
  have hu : M a + (j : ℝ) / 3 ≤ C + R * ((a : ℝ) + j * (n : ℝ)) := by
    simpa only [R, Nat.cast_add, Nat.cast_mul] using (grow j).trans (hM _)
  linarith only [hi, hu]

/-- The discarded final partial block has no effect on the limiting rate. -/
lemma lowerRate {L m n : ℕ} {q σ : ℝ} {V : ℕ → ℝ} (hk : n + m ≠ 0)
    (hv : Tendsto (fun N => V N / N) atTop (𝓝 σ))
    (h : ∃ᶠ N : ℕ in atTop, q * ((N / (n + m) : ℕ) : ℝ) ≤ 312 * (L : ℝ) * V N) :
    q / ((n + m : ℕ) : ℝ) ≤ 312 * (L : ℝ) * σ := by
  have hk' : 0 < ((n + m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have ht : Tendsto (fun N : ℕ => ((N / (n + m) : ℕ) : ℝ) / N) atTop
      (𝓝 (1 / ((n + m : ℕ) : ℝ))) := by
    have e (N : ℕ) : 1 / ((n + m : ℕ) : ℝ) * N = (N : ℝ) / ((n + m : ℕ) : ℝ) := by
      rw [mul_comm, mul_one_div]
    simpa only [Function.comp_def, e, Nat.floor_div_eq_div] using
      (tendsto_nat_floor_mul_div_atTop (one_div_pos.mpr hk').le).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [← mul_one_div q _]
  refine le_of_tendsto_of_tendsto_of_frequently (ht.const_mul q)
    (hv.const_mul (312 * (L : ℝ))) ?_
  exact h.mono fun N hN => by
    simpa only [← mul_div_assoc] using div_le_div_of_nonneg_right hN (Nat.cast_nonneg (α := ℝ) N)

end TetrominoDeposition.FiniteRing.Test
