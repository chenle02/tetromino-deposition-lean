/-
Le Chen. For T:uniform-lower: the mean difference of the flat scores at two sites, at every
positive fraction. The second moment grows by a fixed amount for each site and the fourth is
at most of the order of the square of the distance, so the first is at least of order √r.
Book, Chapter 15; there the first moment is bounded by the prices directly.
-/
module

public import TetrominoDeposition.Mix.ProfileLower
public import TetrominoDeposition.Mix.PositiveOrderClosure
import TetrominoDeposition.Mix.ComparisonGradient

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix.UniformLowerProof

open Ages (Diagram)

universe v

/-- A lower bound for the second moment and an upper bound for the fourth bound the first. -/
lemma first_of_moments {S : Type*} [MeasurableSpace S] {P : Measure S} {Y : S → ℝ}
    {b M n : ℝ} (hb : 0 < b) (hM : 0 < M) (hn : 0 < n) (i1 : Integrable (fun ω => |Y ω|) P)
    (i2 : Integrable (fun ω => Y ω ^ 2) P) (i4 : Integrable (fun ω => Y ω ^ 4) P)
    (h2 : b * n ≤ ∫ ω, Y ω ^ 2 ∂P) (h4 : ∫ ω, Y ω ^ 4 ∂P ≤ M * n ^ 2) :
    b / (2 * √(2 * M / b)) * √n ≤ ∫ ω, |Y ω| ∂P := by
  set l := √(2 * M / b)
  have hl : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hl2 : l ^ 2 = 2 * M / b := Real.sq_sqrt (by positivity)
  have hq : 0 < √n := Real.sqrt_pos.2 hn
  have hq2 : √n ^ 2 = n := Real.sq_sqrt hn.le
  set K := l * √n
  have hK : 0 < K := mul_pos hl hq
  have hK2 : K ^ 2 = 2 * M / b * n := by rw [mul_pow, hl2, hq2]
  have pt (y : ℝ) : y ^ 2 ≤ K * |y| + y ^ 4 / K ^ 2 := by
    rw [← sq_abs y, show y ^ 4 = |y| ^ 4 from (Even.pow_abs (by decide) y).symm]
    have ha := abs_nonneg y
    rcases le_total |y| K with h | h
    · have : 0 ≤ |y| ^ 4 / K ^ 2 := by positivity
      nlinarith
    · have : |y| ^ 2 ≤ |y| ^ 4 / K ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have := pow_le_pow_left₀ hK.le h 2
        nlinarith [sq_nonneg |y|]
      have : 0 ≤ K * |y| := by positivity
      linarith
  have h : ∫ ω, Y ω ^ 2 ∂P ≤ K * ∫ ω, |Y ω| ∂P + (∫ ω, Y ω ^ 4 ∂P) / K ^ 2 := by
    rw [← integral_const_mul, ← integral_div, ← integral_add (i1.const_mul K) (i4.div_const _)]
    exact integral_mono i2 ((i1.const_mul K).add (i4.div_const _)) fun ω => pt (Y ω)
  have h' : (∫ ω, Y ω ^ 4 ∂P) / K ^ 2 ≤ b * n / 2 := by
    rw [div_le_iff₀ (by positivity), hK2]
    refine h4.trans (le_of_eq ?_)
    field_simp
  have k : b * √n * √n ≤ 2 * l * (∫ ω, |Y ω| ∂P) * √n := by
    have e : b * √n * √n = b * n := by rw [mul_assoc, ← sq, hq2]
    have e' : 2 * l * (∫ ω, |Y ω| ∂P) * √n = 2 * (K * ∫ ω, |Y ω| ∂P) := by simp only [K]; ring
    rw [e, e']
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [le_of_mul_le_mul_right k hq]

/-- E X_r² ≥ ξ (r-1) in the range of `UniformEnergyGain`. -/
lemma square_growth {S : Type*} [MeasurableSpace S] {X : Diagram S} {T a ξ : ℝ}
    (H : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * (1 + X.fluct T 0) ^ 2 ≤ a * T →
      ξ / 2 ≤ (∫ ω, priceGap X T (m+1) ω ^ 2 ∂X.law) / 2 - (∫ ω, priceGap X T m ω ^ 2 ∂X.law) / 2)
    (n : ℕ) (hn : ((n + 1 : ℕ) : ℝ) * (1 + X.fluct T 0) ^ 2 ≤ a * T) :
    ξ * n ≤ ∫ ω, priceGap X T (n+1) ω ^ 2 ∂X.law := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    exact integral_nonneg fun _ => sq_nonneg _
  | succ n ih =>
    have hs := sq_nonneg (1 + X.fluct T 0)
    have h : ((n + 1 : ℕ) : ℝ) * (1 + X.fluct T 0) ^ 2 ≤ a * T := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hs) hn
      exact_mod_cast Nat.le_succ _
    have := ih h
    have := H (n+1) (by omega) h
    push_cast
    linarith

/-- The mean difference at two sites, for every diagram: constants before the fraction. -/
theorem gap_first : ∃ a h : ℝ, 0 < a ∧ 0 < h ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T : ℝ), 2 ≤ T → ∀ r : ℕ, 2 ≤ r →
      (r : ℝ) * (1 + X.fluct T 0) ^ 2 ≤ a * T →
        h * √(r : ℝ) ≤ ∫ ω, |priceGap X T r ω| ∂X.law := by
  obtain ⟨a, ξ, ha, hξ, H⟩ := energy_gain.{v} uniformSetGain
  obtain ⟨-, -, -, -, -, -, -, -, ⟨O, hO⟩, -⟩ := before_determinant.{v}
  let M := max 1 (O 4)
  have hM : 0 < M := lt_max_of_lt_left one_pos
  refine ⟨a, ξ / 2 / (2 * √(2 * M / (ξ / 2))), ha, by positivity, fun S _ X T hT r hr hk => ?_⟩
  have hα : (X.α : ℝ) ≤ T := by linarith [X.α.2.2]
  have hr0 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have i4 : Integrable (fun ω => priceGap X T r ω ^ 4) X.law := by
    simpa only [Even.pow_abs (by decide : Even 4)] using gap_pow_int X hα r 4
  refine first_of_moments (by positivity) hM (by linarith)
    (by simpa only [pow_one] using gap_pow_int X hα r 1)
    (by simpa only [sq_abs] using gap_pow_int X hα r 2) i4 ?_ ?_
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have := square_growth (fun m hm h => (H S X T hT m hm h).2.2) n hk
    push_cast at hr0 ⊢
    nlinarith
  · obtain ⟨i, b⟩ := hO S X T (by linarith) 4 r 0 (by norm_num) (by omega)
    rw [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at b
    refine (integral_mono i4 i fun ω => ?_).trans
      (b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have := Comparison.le_oscillation (n := r) (y := 0) (i := (r : ℤ))
      (fun i => X.score 0 T 0 i ω) (by simp)
    rw [abs_sub_comm] at this
    change priceGap X T r ω ^ 4 ≤ _
    rw [← Even.pow_abs (by decide : Even 4)]
    exact pow_le_pow_left₀ (abs_nonneg _) this 4

end TetrominoDeposition.Mix.UniformLowerProof
