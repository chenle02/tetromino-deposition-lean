/-
Le Chen. Numbers for the first bond: each term of the cover at distance one is bounded by a
product of two geometric sequences. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LocalCoverTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

namespace SpatialTest

/-- At ω = 1/2 the scale against its discount is a power of √A. -/
lemma sqrt_pow_cancel {A : ℝ} (hA : 0 < A) (j : ℕ) :
    A^j * A^(-((j:ℝ)*(1/2))) = Real.sqrt A ^ j := by
  have hB : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have e₁ : A^(-((j:ℝ)*(1/2))) = (Real.sqrt A ^ j)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hA.le, ← Real.rpow_neg hA.le]
    congr 1; ring
  have e₂ : A^j = Real.sqrt A ^ j * Real.sqrt A ^ j := by
    rw [← mul_pow, Real.mul_self_sqrt hA.le]
  rw [e₁, e₂]
  field_simp

/-- A power against an exponential. -/
lemma pow_le_exp_half {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (m : ℕ) :
    y^m * Real.exp (-(c*y)) ≤ (m.factorial * (2/c)^m) * Real.exp (-(c*y/2)) := by
  have h := Real.pow_div_factorial_le_exp (x:=c*y/2) (by positivity) m
  have hf : (0:ℝ) < m.factorial := by positivity
  have h₁ : (c*y/2)^m ≤ m.factorial * Real.exp (c*y/2) := by
    rw [div_le_iff₀ hf] at h; linarith
  have h₂ : y^m = (2/c)^m * (c*y/2)^m := by
    rw [← mul_pow]; congr 1; field_simp
  have e : Real.exp (-(c*y)) = Real.exp (-(c*y/2)) * Real.exp (-(c*y/2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e' : Real.exp (c*y/2) * Real.exp (-(c*y/2)) = 1 := by
    rw [← Real.exp_add]; simp
  calc y^m * Real.exp (-(c*y)) = (2/c)^m * ((c*y/2)^m * Real.exp (-(c*y/2))) *
        Real.exp (-(c*y/2)) := by rw [h₂, e]; ring
    _ ≤ (2/c)^m * (m.factorial * Real.exp (c*y/2) * Real.exp (-(c*y/2))) *
        Real.exp (-(c*y/2)) := by gcongr
    _ = _ := by rw [mul_assoc (m.factorial:ℝ), e']; ring

/-- The term of the cover at allowance k and level j, with the weight
(k+2)^p, against a product of geometric sequences. -/
lemma tail_term {A C c : ℝ} (hA : 1 < A) (hC : 0 < C) (hc : 0 < c) (D : ℝ) (p : ℕ) :
    ∃ M r₁ r₂ : ℝ, 0 ≤ M ∧ 0 < r₁ ∧ r₁ < 1 ∧ 0 < r₂ ∧ r₂ < 1 ∧ ∀ k j : ℕ,
      ((k:ℝ)+2)^p * (C * (1 + scaleAt (((1:ℕ):ℝ)+k) A j)^C *
        Real.exp (-(c * (1:ℝ)^D * scaleAt (((1:ℕ):ℝ)+k) A j * A^(-((j:ℝ)*(1/2)))))) ≤
      M * r₁^k * r₂^j := by
  have hA0 : 0 < A := lt_trans one_pos hA
  obtain ⟨B,hBd⟩ : ∃ B : ℝ, B = Real.sqrt A := ⟨_,rfl⟩
  have hB1 : 1 < B := by
    rw [hBd, Real.lt_sqrt (by norm_num)]; simpa using hA
  have hBB : B*B = A := by rw [hBd]; exact Real.mul_self_sqrt hA0.le
  obtain ⟨δ,hδd⟩ : ∃ δ : ℝ, δ = B - 1 := ⟨_,rfl⟩
  have hδ : 0 < δ := by rw [hδd]; linarith
  obtain ⟨m₁,hm₁⟩ : ∃ m₁ : ℕ, m₁ = ⌈C⌉₊ := ⟨_,rfl⟩
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m = p + 2*m₁ := ⟨_,rfl⟩
  refine ⟨C * 2^(p+m₁) * (m.factorial * (2/c)^m),Real.exp (-(c/2)),Real.exp (-(c*δ/2)),
    by positivity,Real.exp_pos _,
    (Real.exp_lt_exp.2 (by linarith : -(c/2) < 0)).trans_eq Real.exp_zero,Real.exp_pos _,
    (Real.exp_lt_exp.2 (by nlinarith : -(c*δ/2) < 0)).trans_eq Real.exp_zero,fun k j => ?_⟩
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hBj : 1 ≤ B^j := one_le_pow₀ hB1.le
  obtain ⟨y,hyd⟩ : ∃ y : ℝ, y = (1+(k:ℝ)) * B^j := ⟨_,rfl⟩
  have hy1 : 1 ≤ y := by rw [hyd]; nlinarith
  have hS : scaleAt (((1:ℕ):ℝ)+k) A j = (1+(k:ℝ)) * A^j := by
    simp only [scaleAt, Nat.cast_one]
  have hSy : (1+(k:ℝ)) * A^j ≤ y^2 := by
    rw [hyd, mul_pow, ← hBB, mul_pow, ← sq]
    have : (1+(k:ℝ)) ≤ (1+(k:ℝ))^2 := by nlinarith
    have : 0 ≤ (B^j)^2 := by positivity
    nlinarith
  have hexp : c * (1:ℝ)^D * ((1+(k:ℝ)) * A^j) * A^(-((j:ℝ)*(1/2))) = c*y := by
    rw [Real.one_rpow, mul_one, mul_assoc, mul_assoc (1+(k:ℝ)), sqrt_pow_cancel hA0, ← hBd, hyd]
  rw [hS, hexp]
  have h1 : ((k:ℝ)+2)^p ≤ 2^p * y^p := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ p
    rw [hyd]; nlinarith
  have h2 : (1 + (1+(k:ℝ)) * A^j)^C ≤ 2^m₁ * y^(2*m₁) := by
    have hb1 : 1 ≤ 1 + (1+(k:ℝ)) * A^j := by
      have : 0 ≤ (1+(k:ℝ)) * A^j := by positivity
      linarith
    have hCm : C ≤ m₁ := by rw [hm₁]; exact Nat.le_ceil C
    calc (1 + (1+(k:ℝ)) * A^j)^C ≤ (1 + (1+(k:ℝ)) * A^j)^(m₁:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb1 hCm
      _ = (1 + (1+(k:ℝ)) * A^j)^m₁ := Real.rpow_natCast _ _
      _ ≤ (2*y^2)^m₁ := pow_le_pow_left₀ (by linarith) (by nlinarith) m₁
      _ = 2^m₁ * y^(2*m₁) := by rw [mul_pow, ← pow_mul]
  have hy0 : 0 ≤ y := by linarith
  have h3 := pow_le_exp_half hc hy0 m
  have hyb : 1 + (k:ℝ) + j*δ ≤ y := by
    have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ δ by linarith) j
    rw [hδd, add_sub_cancel] at hb
    rw [hyd]
    have : (0:ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have h4 : Real.exp (-(c*y/2)) ≤ Real.exp (-(c/2))^k * Real.exp (-(c*δ/2))^j := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have e₀ := Real.exp_pos (-(c*y))
  calc ((k:ℝ)+2)^p * (C * (1 + (1+(k:ℝ)) * A^j)^C * Real.exp (-(c*y)))
      ≤ (2^p * y^p) * (C * (2^m₁ * y^(2*m₁)) * Real.exp (-(c*y))) := by gcongr
    _ = C * 2^(p+m₁) * (y^m * Real.exp (-(c*y))) := by rw [hm, pow_add, pow_add]; ring
    _ ≤ C * 2^(p+m₁) * ((m.factorial * (2/c)^m) * Real.exp (-(c*y/2))) := by gcongr
    _ ≤ C * 2^(p+m₁) * ((m.factorial * (2/c)^m) *
          (Real.exp (-(c/2))^k * Real.exp (-(c*δ/2))^j)) := by gcongr
    _ = _ := by ring

end SpatialTest

end TetrominoDeposition.Cell
