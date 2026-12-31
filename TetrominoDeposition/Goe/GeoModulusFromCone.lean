/-
Le Chen. T5 of the short route: the modulus in a window from the modulus in a cone. At large
durations crossing reduces all starts of the window to the two extreme ones. At bounded
durations there are boundedly many pairs, and the point tails serve.
-/
module

public import TetrominoDeposition.Goe.GeoConeTarget
public import TetrominoDeposition.Goe.GeoCrossSandwich
public import TetrominoDeposition.Goe.GeoBoundedTail

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe
namespace Geo

/-- A multiple of L^(2/3) is at most L once L is large. -/
lemma scale_le (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ L : ℕ, K ≤ L → M * (L : ℝ) ^ (2 / 3 : ℝ) ≤ L := by
  refine ⟨⌈M ^ 3⌉₊ + 1, by omega, fun L hL => ?_⟩
  have h : M ^ 3 ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈M ^ 3⌉₊ ≤ L))
  have h0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hs : M ≤ (L : ℝ) ^ (1 / 3 : ℝ) := by
    have := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hM, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at this
  calc _ ≤ (L : ℝ) ^ (1 / 3 : ℝ) * (L : ℝ) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
    _ = L := by rw [← Real.rpow_add h0]; norm_num

/-- The offset in units of L^(2/3). -/
lemma offset_le {i j : ℤ} {L : ℕ} {J : ℝ} (hL : 1 ≤ L)
    (h : |(j : ℝ) - i - L / 3| ≤ J * (L : ℝ) ^ (2 / 3 : ℝ)) : |offset i L j| ≤ J := by
  have hS : 0 < (L : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hL) _
  unfold offset
  rwa [abs_div, abs_of_pos hS, div_le_iff₀ hS]

/-- An event covered by two events of cost A exp(-u). -/
lemma two_cover {T : Type} [MeasurableSpace T] {μ : Measure T} {E F G : Set T} {A C u : ℝ}
    (hA : 0 ≤ A) (hC : 2 * A ≤ C) (h : E ⊆ F ∪ G)
    (hF : μ F ≤ ENNReal.ofReal (A * Real.exp (-u)))
    (hG : μ G ≤ ENNReal.ofReal (A * Real.exp (-u))) :
    μ E ≤ ENNReal.ofReal (C * Real.exp (-u)) := by
  have e := Real.exp_pos (-u)
  calc _ ≤ _ := (measure_mono h).trans (measure_union_le _ _)
    _ ≤ _ := add_le_add hF hG
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **The modulus in a window from the modulus in a cone.** -/
theorem modulusFromCone : ModulusFromCone := by
  intro hc hp hm J hJ
  obtain ⟨A, δ, hA, hδ, hm⟩ := hm
  obtain ⟨K, hK1, hK⟩ := scale_le (2 * J / δ + 3 * (2 * J + 1)) (by positivity)
  obtain ⟨B, hB, hb⟩ := bounded_tail hp (⌈(J + 2) * K⌉₊)
  have hC : 0 < 2 * A * (2 * J + 1) + 2 * B := by positivity
  refine ⟨2 * A * (2 * J + 1) + 2 * B, hC, ?_⟩
  intro T _ μ _ w hw l a e L b u hL hb1 hbS hu
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set S := (L : ℝ) ^ (2 / 3 : ℝ) with hSdef
  have hS : 1 ≤ S := Real.one_le_rpow hL' (by norm_num)
  have hSL : S ≤ L := Real.rpow_le_self_of_one_le hL' (by norm_num)
  have hJS : 1 ≤ J * S := one_le_mul_of_one_le_of_one_le hJ hS
  have hr : 1 ≤ √(b : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hb1)
  have cast {j : ℤ} (hj : j ∈ Icc e (e + b)) : (e : ℝ) ≤ j ∧ (j : ℝ) ≤ e + b :=
    ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  rcases le_total L K with hLK | hLK
  · -- bounded durations
    have hKr : (L : ℝ) ≤ K := by exact_mod_cast hLK
    set N := ⌈(J + 2) * K⌉₊
    have hN : J * S + L + S ≤ N := by
      refine le_trans ?_ (Nat.le_ceil _)
      nlinarith [mul_le_mul_of_nonneg_left (hSL.trans hKr) (by linarith : 0 ≤ J)]
    have hLN : L ≤ N := by
      have : (L : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have big := hb T μ w hw l a L u hL hLN hu
    have cost : ENNReal.ofReal (B * Real.exp (-u)) ≤
        ENNReal.ofReal ((2 * A * (2 * J + 1) + 2 * B) * Real.exp (-u)) := by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have : 0 ≤ 2 * A * (2 * J + 1) := by positivity
      linarith
    have split {x y : ℝ} (h : (2 * A * (2 * J + 1) + 2 * B) * u * √b < |x - y|) :
        B * u < |x| ∨ B * u < |y| := by
      by_contra! hxy
      have h1 : 2 * B * u ≤ (2 * A * (2 * J + 1) + 2 * B) * u * √b := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hr)
        have : 0 ≤ 2 * A * (2 * J + 1) * u := by positivity
        linarith
      linarith [abs_sub x y]
    constructor
    · refine (measure_mono ?_).trans (big.trans cost)
      rintro τ ⟨i, j, j', r, r', hi, he, hj, hj', hlt⟩
      have near {k : ℤ} (hk : k ∈ Icc e (e + b)) : |(k : ℝ) - a| ≤ N := by
        have := cast hk
        rw [abs_le] at he ⊢
        constructor <;> linarith
      rcases split hlt with h | h
      · exact ⟨i, j, r, by linarith, near hj, h⟩
      · exact ⟨i, j', r', by linarith, near hj', h⟩
    · refine (measure_mono ?_).trans (big.trans cost)
      rintro τ ⟨i, i', j, r, r', he, hj, hi, hi', hlt⟩
      have near {k : ℤ} (hk : k ∈ Icc e (e + b)) : |(k : ℝ) - a| ≤ N := by
        have := cast hk
        rw [abs_le] at he ⊢
        constructor <;> linarith
      have hj' : |(j : ℝ) - a| ≤ N := by
        rw [abs_le] at hj ⊢
        constructor <;> linarith
      rcases split hlt with h | h
      · exact ⟨i, j, r, near hi, hj', h⟩
      · exact ⟨i', j, r', near hi', hj', h⟩
  · -- large durations
    have hlarge := hK L hLK
    rw [← hSdef, add_mul] at hlarge
    have hcone : 2 * J * S ≤ δ * L := by
      have h1 : 2 * J / δ * S ≤ L := by
        have : 0 ≤ 3 * (2 * J + 1) * S := by positivity
        linarith
      calc 2 * J * S = δ * (2 * J / δ * S) := by field_simp
        _ ≤ δ * L := mul_le_mul_of_nonneg_left h1 hδ.le
    have hwide : 3 * (2 * J * S + S) ≤ L := by
      have : 0 ≤ 2 * J / δ * S := by positivity
      linarith
    have cost : 2 * A ≤ 2 * A * (2 * J + 1) + 2 * B := by
      nlinarith [mul_pos hA (by linarith : 0 < J)]
    have level : A * (2 * J + u) * √b ≤ (2 * A * (2 * J + 1) + 2 * B) * u * √b := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h1 : 2 * J + u ≤ (2 * J + 1) * u := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 hA.le
      have h3 : 0 ≤ A * ((2 * J + 1) * u) := by positivity
      have h4 : 0 ≤ 2 * B * u := by positivity
      linarith
    constructor
    · by_cases he : |(e : ℝ) - a - L / 3| ≤ J * S
      swap
      · simp [he]
      set p := ⌊J * S⌋
      have hp0 : (0 : ℝ) ≤ p := by exact_mod_cast Int.floor_nonneg.2 (by linarith : 0 ≤ J * S)
      have hpS : (p : ℝ) ≤ J * S := Int.floor_le _
      have he' := abs_le.1 he
      have o₀ : |offset (a - p) L e| ≤ 2 * J := offset_le hL <| by
        push_cast
        rw [abs_le]
        constructor <;> linarith
      have o₁ : |offset (a + p) L e| ≤ 2 * J := offset_le hL <| by
        push_cast
        rw [abs_le]
        constructor <;> linarith
      refine two_cover hA.le cost ?_
        (hm T μ w hw l (a - p) e L b (2 * J) u hL hb1 hbS (by linarith) hu o₀ hcone).1
        (hm T μ w hw l (a + p) e L b (2 * J) u hL hb1 hbS (by linarith) hu o₁ hcone).1
      rintro τ ⟨i, j, j', -, -, hi, -, hj, hj', hlt⟩
      have hi' : |i - a| ≤ p := Int.le_floor.2 (by push_cast; exact hi)
      rw [abs_le] at hi'
      have reach {k : ℤ} (hk : k ∈ Icc e (e + b)) : Reach (a - p) L k ∧ Reach (a + p) L k := by
        have := cast hk
        have h1 : ((a + p : ℤ) : ℝ) ≤ k := by push_cast; linarith
        have h2 : (k : ℝ) ≤ ((a - p + L : ℤ) : ℝ) := by push_cast; linarith
        have h1' : a + p ≤ k := by exact_mod_cast h1
        have h2' : k ≤ a - p + L := by exact_mod_cast h2
        have : 0 ≤ p := by exact_mod_cast hp0
        unfold Reach
        omega
      have s := ends_sandwich (w := w τ) (l := l) hc (by omega : a - p ≤ i) (by omega : i ≤ a + p)
        (reach hj).1 (reach hj').1 (reach hj).2 (reach hj').2
      rcases le_max_iff.1 s with s | s
      · exact Or.inl ⟨j, j', (reach hj).1, (reach hj').1, hj, hj', by linarith⟩
      · exact Or.inr ⟨j, j', (reach hj).2, (reach hj').2, hj, hj', by linarith⟩
    · by_cases he : |(e : ℝ) - a| ≤ J * S
      swap
      · simp [he]
      have he' := abs_le.1 he
      set q := ⌈(a : ℝ) + L / 3 - J * S⌉
      set r := ⌊(a : ℝ) + L / 3 + J * S⌋
      have q1 : (a : ℝ) + L / 3 - J * S ≤ q := Int.le_ceil _
      have q2 : (q : ℝ) < a + L / 3 - J * S + 1 := Int.ceil_lt_add_one _
      have r1 : (r : ℝ) ≤ a + L / 3 + J * S := Int.floor_le _
      have r2 : (a : ℝ) + L / 3 + J * S < r + 1 := Int.lt_floor_add_one _
      have oq : |offset e L q| ≤ 2 * J := offset_le hL <| by
        rw [abs_le]
        constructor <;> linarith
      have or : |offset e L r| ≤ 2 * J := offset_le hL <| by
        rw [abs_le]
        constructor <;> linarith
      refine two_cover hA.le cost ?_
        (hm T μ w hw l e q L b (2 * J) u hL hb1 hbS (by linarith) hu oq hcone).2
        (hm T μ w hw l e r L b (2 * J) u hL hb1 hbS (by linarith) hu or hcone).2
      rintro τ ⟨i, i', j, -, -, -, hj, hi, hi', hlt⟩
      have hj' := abs_le.1 hj
      have jq : q ≤ j := Int.ceil_le.2 (by linarith)
      have jr : j ≤ r := Int.le_floor.2 (by linarith)
      have reach {k : ℤ} (hk : k ∈ Icc e (e + b)) : Reach k L q ∧ Reach k L r := by
        have := cast hk
        have h1 : (k : ℝ) ≤ q := by linarith
        have h2 : (r : ℝ) ≤ ((k + L : ℤ) : ℝ) := by push_cast; linarith
        have h1' : k ≤ q := by exact_mod_cast h1
        have h2' : r ≤ k + L := by exact_mod_cast h2
        unfold Reach
        omega
      have s := starts_sandwich (w := w τ) (l := l) hc jq jr
        (reach hi).1 (reach hi').1 (reach hi).2 (reach hi').2
      rcases le_max_iff.1 s with s | s
      · exact Or.inl ⟨i, i', (reach hi).1, (reach hi').1, hi, hi', by linarith⟩
      · exact Or.inr ⟨i, i', (reach hi).2, (reach hi').2, hi, hi', by linarith⟩

end Geo
end TetrominoDeposition.Goe
