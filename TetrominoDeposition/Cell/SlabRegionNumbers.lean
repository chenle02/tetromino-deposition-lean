/-
Le Chen. Numbers for the regular region: a polynomial against the exponential of a power, the
times of the mesh, and the number of tests of one size. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabTests

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Slab

lemma poly_exp {K d β : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (hβ : 0 < β) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ Y : ℝ, 1 ≤ Y → (1 + Y)^K ≤ B * Real.exp (d * Y^β) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (K/β)
  have hm' : K ≤ β * m := by rw [div_le_iff₀ hβ] at hm; linarith
  have f0 : (0:ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  refine ⟨2^K * (m.factorial / d^m) + 1,by
    have : 0 ≤ (2:ℝ)^K * (m.factorial / d^m) := by positivity
    linarith,fun Y hY => ?_⟩
  have y0 : 0 < Y := by linarith
  have e₁ : (1 + Y)^K ≤ 2^K * Y^K := by
    rw [← Real.mul_rpow zero_le_two y0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hK
  have e₂ : Y^K ≤ (Y^β)^m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul y0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY hm'
  have e₃ := Real.pow_div_factorial_le_exp (d * Y^β) (by positivity) m
  have e₄ : (Y^β)^m ≤ m.factorial / d^m * Real.exp (d * Y^β) := by
    rw [mul_pow, div_le_iff₀ f0] at e₃
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have e₅ := mul_le_mul_of_nonneg_left (e₂.trans e₄) (show (0:ℝ) ≤ 2^K by positivity)
  have := Real.exp_pos (d * Y^β)
  nlinarith

/-- The times s − R + m of the mesh, stopped at s. -/
def meshTick (s R : Time) (m : ℕ) : Time := min (s - R + m) s

lemma meshTick_mono (s R : Time) : Monotone (meshTick s R) := fun a b h =>
  min_le_min_right _ (add_le_add_right (by exact_mod_cast h) _)

lemma meshTick_near {s R τ : Time} (h₁ : s - R ≤ τ) (h₂ : τ ≤ s) :
    ∃ m ≤ ⌈(R:ℝ)⌉₊, meshTick s R m ≤ τ ∧ τ ≤ meshTick s R (m+1) ∧
      (meshTick s R (m+1) : ℝ) ≤ meshTick s R m + 1 := by
  let m := ⌊τ - (s - R)⌋₊
  have a₁ : (m : Time) ≤ τ - (s - R) := Nat.floor_le zero_le
  have a₂ : τ - (s - R) < m + 1 := Nat.lt_floor_add_one _
  have e : τ - (s - R) + (s - R) = τ := tsub_add_cancel_of_le h₁
  have a₃ : τ - (s - R) ≤ R := by
    rw [tsub_le_iff_right]
    exact h₂.trans (by rw [add_comm]; exact le_tsub_add)
  refine ⟨m,?_,?_,?_,?_⟩
  · have : (m:ℝ) ≤ R := by exact_mod_cast a₁.trans a₃
    exact_mod_cast this.trans (Nat.le_ceil _)
  · refine (min_le_left _ _).trans ?_
    calc s - R + m ≤ s - R + (τ - (s - R)) := by gcongr
      _ = τ := by rw [add_comm, e]
  · refine le_min ?_ h₂
    calc τ = s - R + (τ - (s - R)) := by rw [add_comm, e]
      _ ≤ s - R + ((m+1 : ℕ) : Time) := by push_cast; gcongr
  · have : meshTick s R (m+1) ≤ meshTick s R m + 1 := by
      unfold meshTick
      rw [← min_add_add_right]
      refine min_le_min (by push_cast; rw [add_assoc]) (by simp)
    exact_mod_cast this

/-- The number of tests of one size. -/
lemma count_room {A G Q : ℝ} (hA : 1 < A) (hG : 1 ≤ G) (hQ : 1 ≤ Q) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (R h X : ℝ) (J W q : ℕ), 1 ≤ R → 1 ≤ h → R ≤ h^Q → h ≤ 296 * X → 1 ≤ X →
      (J:ℝ) ≤ 4 * R → (W:ℝ) ≤ 5 * G * R → (q:ℝ) ≤ X / (A-1) + 1 →
      ((J * J * W + J * W * W * q : ℕ) : ℝ) ≤ K * X^K := by
  have a0 : 0 < A - 1 := by linarith
  let M := 80 * G + 100 * G^2 * (1/(A-1) + 1)
  have hM : 1 ≤ M := by
    have : 0 ≤ 100 * G^2 * (1/(A-1) + 1) := by positivity
    simp only [M]; linarith
  have h296 : (1:ℝ) ≤ (296^Q)^3 := one_le_pow₀ (Real.one_le_rpow (by norm_num) (by linarith))
  refine ⟨M * (296^Q)^3 + (3*Q+1),by nlinarith,fun R h X J W q hR hh hRh hhX hX hJ hW hq => ?_⟩
  have x0 : 0 < X := by linarith
  have r0 : 0 < R := by linarith
  have hq' : (q:ℝ) ≤ (1/(A-1) + 1) * X := by
    have : X/(A-1) + 1 ≤ (1/(A-1) + 1) * X := by
      rw [add_mul, one_div_mul_eq_div]; linarith
    linarith
  have hR' : R ≤ 296^Q * X^Q := by
    rw [← Real.mul_rpow (by norm_num) x0.le]
    exact hRh.trans (Real.rpow_le_rpow (by linarith) hhX (by linarith))
  have hR3 : R^3 ≤ (296^Q)^3 * X^(3*Q) := by
    have := pow_le_pow_left₀ r0.le hR' 3
    rwa [mul_pow, ← Real.rpow_natCast (X^Q), ← Real.rpow_mul x0.le,
      show Q * ((3:ℕ):ℝ) = 3*Q by push_cast; ring] at this
  have t₁ : (J:ℝ) * J * W ≤ (4*R) * (4*R) * (5*G*R) := by gcongr
  have t₂ : (J:ℝ) * W * W * q ≤ (4*R) * (5*G*R) * (5*G*R) * ((1/(A-1) + 1) * X) := by gcongr
  have t₃ : ((J * J * W + J * W * W * q : ℕ) : ℝ) ≤ M * (R^3 * X) := by
    push_cast
    have : 80 * G * R^3 ≤ 80 * G * R^3 * X := le_mul_of_one_le_right (by positivity) hX
    calc (J:ℝ) * J * W + J * W * W * q
        ≤ (4*R) * (4*R) * (5*G*R) + (4*R) * (5*G*R) * (5*G*R) * ((1/(A-1) + 1) * X) :=
          add_le_add t₁ t₂
      _ = 80 * G * R^3 + 100 * G^2 * (1/(A-1) + 1) * (R^3 * X) := by ring
      _ ≤ 80 * G * R^3 * X + 100 * G^2 * (1/(A-1) + 1) * (R^3 * X) := by linarith
      _ = M * (R^3 * X) := by simp only [M]; ring
  have t₄ : R^3 * X ≤ (296^Q)^3 * X^(3*Q+1) := by
    rw [Real.rpow_add x0, Real.rpow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hR3 x0.le
  have t₅ : X^(3*Q+1) ≤ X^(M * (296^Q)^3 + (3*Q+1)) :=
    Real.rpow_le_rpow_of_exponent_le hX (by nlinarith)
  calc ((J * J * W + J * W * W * q : ℕ) : ℝ) ≤ M * (R^3 * X) := t₃
    _ ≤ M * ((296^Q)^3 * X^(3*Q+1)) := by gcongr
    _ = M * (296^Q)^3 * X^(3*Q+1) := by ring
    _ ≤ (M * (296^Q)^3 + (3*Q+1)) * X^(M * (296^Q)^3 + (3*Q+1)) :=
        mul_le_mul (by linarith) t₅ (by positivity) (by nlinarith)

end Slab

end TetrominoDeposition.Cell
