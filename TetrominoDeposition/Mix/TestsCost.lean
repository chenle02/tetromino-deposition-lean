/-
Le Chen. Units B3 and B4 of plan (c): the sum over a family of tests, for abstract costs. The
test j at the radius 2^L costs a weight t at larger allowances, at the prices of `one_cut`.
The proof is that of `failedTestsSupply`. Book, Chapter 19, E:mix-22.
-/
module

public import TetrominoDeposition.Mix.FailedTestsProof

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Mix

/-- **The sum over the tests.** The constants depend on om, ρ, K, c₀, n and on the constants
A₁, D₁, c₁ of one test. -/
theorem tests_cost {om : ℝ} (hom' : om < 1) {ρ K c₀ : ℝ} (n : ℕ) (hρ : 0 < ρ)
    (hK : 0 ≤ K) (hc₀ : 0 < c₀) {A₁ D₁ c₁ : ℝ} (hA₁ : 1 ≤ A₁) (hD₁ : 1 ≤ D₁) (hc₁ : 0 < c₁) :
    ∃ A D c : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c ∧
      ∀ {ι : Type} (I : ℕ → Finset ι) (cost : ℕ → ι → ℝ≥0∞) (t : ℝ → ℝ≥0∞) (h : ℝ),
        Monotone t → (∀ L, ∀ j ∈ I L, ρ * h ≤ 2 ^ L) →
        (∀ L, ((I L).card : ℝ) ≤ K * (2 ^ L) ^ n) →
        (∀ L, ∀ j ∈ I L, cost L j ≤
          ENNReal.ofReal (A₁ * (K * Real.exp (-c₀ * (2:ℝ) ^ ((L:ℝ) * (1 - om))))) *
            t (h + D₁ * 2 ^ L) +
          ENNReal.ofReal A₁ * ∑' l : ℕ, if L < l then
            ENNReal.ofReal (Real.exp (-(c₁ * (2:ℝ) ^ ((l:ℝ) * (1 - om))))) * t (h + D₁ * 2 ^ l)
              else 0) →
        ∑' L, ∑ j ∈ I L, cost L j ≤
          ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2 ^ l then
            ENNReal.ofReal (Real.exp (-c * (2:ℝ) ^ ((l:ℝ) * (1 - om)))) *
              t (D * 2 ^ l) else 0) := by
  have hs : 0 < 1 - om := by linarith
  set c := min c₀ c₁ / 2 with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨M,hM,paid⟩ := radius_paid hs hc (n+1)
  set y : ℕ → ℝ := fun l => (2:ℝ) ^ ((l:ℝ) * (1 - om)) with hy
  have y0 : ∀ l, 0 ≤ y l := fun l => by positivity
  have half : ∀ (b : ℝ), 2 * c ≤ b → ∀ l, ((2:ℝ) ^ l) ^ (n+1) * Real.exp (-b * y l) ≤
      M * Real.exp (-c * y l) := by
    intro b hb l
    have : Real.exp (-b * y l) ≤ Real.exp (-c * y l) * Real.exp (-c * y l) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hb (y0 l)])
    calc _ ≤ ((2:ℝ) ^ l) ^ (n+1) * (Real.exp (-c * y l) * Real.exp (-c * y l)) := by gcongr
      _ = ((2:ℝ) ^ l) ^ (n+1) * Real.exp (-c * y l) * Real.exp (-c * y l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (paid l) (Real.exp_nonneg _)
  have hb₀ : 2 * c ≤ c₀ := by rw [hcdef]; linarith [min_le_left c₀ c₁]
  have hb₁ : 2 * c ≤ c₁ := by rw [hcdef]; linarith [min_le_right c₀ c₁]
  set B : ℝ := A₁ * K * M * (K + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  set D : ℝ := 1/ρ + D₁ with hD
  refine ⟨2 * B + 1,D,c,by linarith,by have : 0 < 1/ρ := by positivity
                                       linarith,hc,?_⟩
  intro ι I cost t h mono near number one
  set g : ℕ → ℝ≥0∞ := fun l => if h ≤ D * 2 ^ l then t (D * 2 ^ l) else 0 with hg
  have weight : ∀ L l : ℕ, L ≤ l → ρ * h ≤ 2 ^ L → t (h + D₁ * 2 ^ l) ≤ g l := by
    intro L l hl hL
    have h₁ : (2:ℝ) ^ L ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
    have h₂ : h ≤ 1/ρ * 2 ^ l := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hρ]; linarith
    have h₃ : 0 ≤ D₁ * (2:ℝ) ^ l := by positivity
    have h₄ : h + D₁ * 2 ^ l ≤ D * 2 ^ l := by rw [hD, add_mul]; linarith
    simp only [hg]
    rw [ite_eq_left (by linarith)]
    exact mono h₄
  let N : ℕ → ℝ≥0∞ := fun L => ENNReal.ofReal (K * (2 ^ L) ^ n)
  let p : ℕ → ℝ≥0∞ := fun L => ENNReal.ofReal (A₁ * (K * Real.exp (-c₀ * y L)))
  let e : ℕ → ℝ≥0∞ := fun l => ENNReal.ofReal (Real.exp (-c₁ * y l))
  let Z : ℕ → ℝ≥0∞ := fun l => ENNReal.ofReal (Real.exp (-c * y l))
  have step : ∀ L, ∑ j ∈ I L, cost L j ≤
      N L * (p L * g L + ENNReal.ofReal A₁ * ∑' l, if L < l then e l * g l else 0) := by
    intro L
    refine (Finset.sum_le_card_nsmul _ _ (p L * g L + ENNReal.ofReal A₁ *
      ∑' l, if L < l then e l * g l else 0) fun j hj => ?_).trans ?_
    · refine (one L j hj).trans (add_le_add (mul_le_mul_right (weight L L le_rfl (near L j hj)) _)
        (mul_le_mul_right (tsum_le_tsum fun l => ?_) _))
      split_ifs with hl
      · rw [← neg_mul]
        exact mul_le_mul_right (weight L l hl.le (near L j hj)) _
      · exact le_rfl
    · rw [nsmul_eq_mul]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (number L)
  have first : ∀ L, N L * p L ≤ ENNReal.ofReal B * Z L := by
    intro L
    simp only [N, p, Z]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hB0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : ((2:ℝ) ^ L) ^ n ≤ ((2:ℝ) ^ L) ^ (n+1) :=
      pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.le_succ n)
    calc _ = A₁ * K * K * (((2:ℝ) ^ L) ^ n * Real.exp (-c₀ * y L)) := by ring
      _ ≤ A₁ * K * K * (((2:ℝ) ^ L) ^ (n+1) * Real.exp (-c₀ * y L)) := by gcongr
      _ ≤ A₁ * K * K * (M * Real.exp (-c * y L)) :=
        mul_le_mul_of_nonneg_left (half c₀ hb₀ L) (by positivity)
      _ ≤ _ := by
        rw [hB]
        have : 0 ≤ A₁ * K * M * Real.exp (-c * y L) := by positivity
        nlinarith
  have later : ∀ l, (∑ L ∈ Finset.range l, N L) * (ENNReal.ofReal A₁ * e l) ≤
      ENNReal.ofReal B * Z l := by
    intro l
    simp only [N, e, Z]
    rw [← ENNReal.ofReal_sum_of_nonneg fun L _ => by positivity,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Finset.sum_nonneg fun L _ => by
        positivity), ← ENNReal.ofReal_mul hB0, ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ K * ((2:ℝ) ^ l) ^ (n+1) * (A₁ * Real.exp (-c₁ * y l)) := by
          gcongr; exact sum_radii n l
      _ = A₁ * K * (((2:ℝ) ^ l) ^ (n+1) * Real.exp (-c₁ * y l)) := by ring
      _ ≤ A₁ * K * (M * Real.exp (-c * y l)) :=
        mul_le_mul_of_nonneg_left (half c₁ hb₁ l) (by positivity)
      _ ≤ _ := by
        rw [hB]
        have : 0 ≤ A₁ * K * M * Real.exp (-c * y l) * K := by positivity
        nlinarith
  calc _ ≤ _ := tsum_le_tsum step
    _ ≤ 2 * ENNReal.ofReal B * ∑' l, Z l * g l := sum_paid N p e g Z _ _ first later
    _ ≤ ENNReal.ofReal (2 * B + 1) * ∑' l, Z l * g l := by
        refine mul_le_mul_left ?_ _
        rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by
        congr 1
        refine tsum_congr fun l => ?_
        simp only [hg, Z, hy]
        split_ifs <;> simp

end TetrominoDeposition.Mix
