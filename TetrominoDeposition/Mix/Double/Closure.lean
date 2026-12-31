/-
Le Chen. L:mix-double: the response at twice the age is twice the
response, with one power of the age and one constant for all diagrams, limits and walks. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Double.Triples

@[expose] public section
noncomputable section

universe v

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Profile)

namespace Double

variable {lo hi : ℝ≥0} {γ e K : ℝ} {N : ℕ}

/-- The covariance formula at the two ages n and 2n with the same radius. -/
theorem radius_error (hP : UniformResponse.{v}) (hlo : 0 < lo) (hle : lo ≤ hi) {ε δ : ℝ}
    (he : 0 < ε) (hd : 0 < δ) : ∃ G : ℝ, 0 < G ∧ ∀ᶠ i in far.{v} lo hi γ e K N,
      |(i.D : ℝ) ^ 2 * responseAt i.X i.ξ i.n - squareCov i.X i.ξ i.n (rad ε i)| ≤
          G * (i.n : ℝ) ^ (-δ) * i.A ^ 3 ∧
        |(i.D : ℝ) ^ 2 * responseAt i.X i.ξ (2 * i.n) - squareCov i.X i.ξ (2 * i.n) (rad ε i)| ≤
          G * (i.n : ℝ) ^ (-δ) * i.A ^ 3 := by
  obtain ⟨c, C, H, n₀, -, -, hH, -, h⟩ := hP lo hi hlo hle
  let m := δ / ε
  have hm : 0 < m := div_pos hd he
  have hHm := hH m
  refine ⟨H m * 8 * 4 ^ m, by positivity, ?_⟩
  filter_upwards [far_ge (max n₀ 1), far_power 4 he] with i hi hp
  have hn₀ := (le_max_left _ _).trans hi
  have ht : (1 : ℝ) ≤ i.n := by exact_mod_cast (le_max_right _ _).trans hi
  have ht0 : (0 : ℝ) < i.n := by linarith
  have hA := i.scale.1
  have hr := rad_ge ε i
  have one (p : ℕ) (B : ℝ) (hp₀ : n₀ ≤ p) (hB : IsScale i.X p B) (hBA : B ≤ 2 * i.A) :
      |(i.D : ℝ) ^ 2 * responseAt i.X i.ξ p - squareCov i.X i.ξ p (rad ε i)| ≤
        H m * 8 * 4 ^ m * (i.n : ℝ) ^ (-δ) * i.A ^ 3 := by
    have hB0 : 0 < B := one_pos.trans_le hB.1
    have hB2 : B ^ 2 ≤ 4 * i.A ^ 2 :=
      (pow_le_pow_left₀ hB0.le hBA 2).trans_eq (by ring)
    have hB3 : B ^ 3 ≤ 8 * i.A ^ 3 :=
      (pow_le_pow_left₀ hB0.le hBA 3).trans_eq (by ring)
    have hw : B ^ 2 ≤ rad ε i :=
      (hB2.trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _))).trans hr
    have hq : (i.n : ℝ) ^ ε / 4 ≤ (rad ε i : ℝ) / B ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hB2 (by positivity : 0 ≤ (i.n : ℝ) ^ ε / 4)
      linarith
    have hpow : ((rad ε i : ℝ) / B ^ 2) ^ (-m) ≤ 4 ^ m * (i.n : ℝ) ^ (-δ) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hq (neg_nonpos.2 hm.le)).trans_eq ?_
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul ht0.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
      congr 2
      dsimp [m]
      field_simp
    refine ((h i.S i.X i.D i.low i.high i.ξ i.walk p B hp₀ hB).2.2.2.2 m hm _ hw).trans ?_
    calc _ ≤ H m * (8 * i.A ^ 3) * (4 ^ m * (i.n : ℝ) ^ (-δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB3 hHm.le) hpow (by positivity) (by positivity)
      _ = _ := by ring
  obtain ⟨B, hB, -, hBA⟩ := Restrict.scale_double ht i.scale
  have h₂ := one (2 * i.n) B (by omega) (by push_cast; exact hB) hBA
  push_cast at h₂
  exact ⟨one i.n i.A hn₀ i.scale (by linarith), h₂⟩

end Double

open Double

/-- L:mix-double from its inputs. The relation of the scale gives 1 ≤ A and A² ≤ n, so the lower
bound of the scale is not used. -/
theorem doublingSupply : DoublingSupply.{v} := by
  intro _ hU hR hP lo hi γ e K N hlo hle hγ he hK
  obtain ⟨U, hξ⟩ := Restrict.walkRough hi
  obtain ⟨O, hO⟩ := hU
  let ε := min (e / 10) (γ / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε₁ : ε ≤ e / 10 := min_le_left _ _
  have hε₂ : ε ≤ γ / 2 := min_le_right _ _
  let δ := e - 5 * ε
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have rξ (i : Case.{v} lo hi γ e K N) : RoughBy U i.ξ := hξ i.D i.high i.ξ i.walk
  have rν (i : Case.{v} lo hi γ e K N) : RoughBy O i.ν := (hO i.S i.X i.ν i.flat).2
  have inv (i : Case.{v} lo hi γ e K N) : i.X.Invariant i.ν := (hO i.S i.X i.ν i.flat).1
  obtain ⟨G, hG, h₁⟩ := radius_error (γ := γ) (e := e) (K := K) (N := N) hP hlo hle hε hδ
  obtain ⟨B, hB, h₂⟩ := gains_compared hR rξ hε δ hδ
  obtain ⟨C, hC, h₃⟩ := triples_compared hR rξ rν inv hε (by linarith) he hK
  obtain ⟨n₀, h⟩ := far_iff.1 ((h₁.and h₂).and h₃)
  have hl : (0 : ℝ) < lo := by exact_mod_cast hlo
  refine ⟨δ, (3 * G + B + C) / (lo : ℝ) ^ 2, max n₀ 1, hδ, by positivity, le_max_right _ _, ?_⟩
  intro S _ X ν hflat D hD₁ hD₂ ξ _ hw hclose n A hn hA
  obtain ⟨⟨⟨a₁, a₂⟩, b⟩, c⟩ := h
    { S := S, X := X, ν := ν, flat := hflat, D := D, low := hD₁, high := hD₂, ξ := ξ, walk := hw,
      close := hclose, n := n, A := A, scale := hA } ((le_max_left _ _).trans hn)
  dsimp only at a₁ a₂ b c
  rw [show 5 * ε - e = -δ by dsimp only [δ]; ring] at c
  have hA3 : 1 ≤ A ^ 3 := one_le_pow₀ hA.1
  let w := (n : ℝ) ^ (-δ)
  have hw0 : 0 ≤ w := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have b' := b.trans (le_mul_of_one_le_right (mul_nonneg hB.le hw0) hA3)
  have hD : (lo : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := pow_le_pow_left₀ hl.le (by exact_mod_cast hD₁) 2
  have hh : (D : ℝ) ^ 2 * |responseAt X ξ (2 * n) - 2 * responseAt X ξ n| ≤
      (3 * G + B + C) * w * A ^ 3 := by
    rw [← abs_of_nonneg (sq_nonneg (D : ℝ)), ← abs_mul]
    rw [abs_le] at a₁ a₂ b' c ⊢
    dsimp only [w] at *
    constructor <;> linarith only [a₁.1, a₁.2, a₂.1, a₂.2, b'.1, b'.2, c.1, c.2]
  have hf := (mul_le_mul_of_nonneg_right hD (abs_nonneg _)).trans hh
  calc _ ≤ ((3 * G + B + C) * w * A ^ 3) / (lo : ℝ) ^ 2 :=
        (le_div_iff₀ (by positivity)).2 (by rwa [mul_comm])
    _ = _ := by ring

end TetrominoDeposition.Mix
