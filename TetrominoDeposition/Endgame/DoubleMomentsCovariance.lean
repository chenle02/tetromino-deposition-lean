/-
Le Chen. The covariance with the square of the endpoint difference. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DoubleMomentsRates

@[expose] public section
noncomputable section

open MeasureTheory Filter Finset

namespace TetrominoDeposition.Endgame.Three

variable {P Q : Measure Point} {D B : ℝ}

/-- Two successive differences, with their integrability and total error. -/
lemma Matched.sub {f g : Point → ℝ} (hf : Matched P Q D f) (hg : Matched P Q D g) :
    Matched P Q (2*D) (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, ?_⟩
  rw [integral_sub hf.1 hg.1, integral_sub hf.2.1 hg.2.1, abs_le]
  constructor <;> linarith [abs_le.mp hf.2.2, abs_le.mp hg.2.2]

lemma matched_square (h : ∀ s : List (Fin 3), s.length ≤ 3 → Matched P Q D (poly s)) :
    Matched P Q (2*(2*D)) (fun x => (x 1 - x 2)^2) := by
  have hm := ((h [1,1] (by decide)).sub (h [1,2] (by decide))).sub
    ((h [2,1] (by decide)).sub (h [2,2] (by decide)))
  convert hm using 1
  funext x
  simp only [poly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

lemma matched_cubic (h : ∀ s : List (Fin 3), s.length ≤ 3 → Matched P Q D (poly s)) :
    Matched P Q (2*(2*D)) (fun x => x 0 * (x 1 - x 2)^2) := by
  have hm := ((h [0,1,1] (by decide)).sub (h [0,1,2] (by decide))).sub
    ((h [0,2,1] (by decide)).sub (h [0,2,2] (by decide)))
  convert hm using 1
  funext x
  simp only [poly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

lemma square_mean (h : Small P B) (hi : Integrable (fun x : Point => (x 1 - x 2)^2) P) :
    |∫ x : Point, (x 1 - x 2)^2 ∂P| ≤ 4*B := by
  have h₁ := (h 1).2.2.1
  have h₂ := (h 2).2.2.1
  rw [abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  refine (integral_mono hi ((h₁.add h₂).const_mul 2) ?_).trans ?_
  · intro x
    change (x 1 - x 2)^2 ≤ 2 * (x 1 ^ 2 + x 2 ^ 2)
    nlinarith [sq_nonneg (x 1 + x 2)]
  · simp only [Pi.add_apply, integral_const_mul, integral_add h₁ h₂]
    linarith [(h 1).2.2.2, (h 2).2.2.2]

/-- Direct expansion needs integrability of the product and the two factors. -/
lemma cov_expand [IsProbabilityMeasure P] {X Y : Point → ℝ}
    (hx : Integrable X P) (hy : Integrable Y P) (hxy : Integrable (fun x => X x * Y x) P) :
    ProbabilityTheory.covariance X Y P =
      (∫ x, X x * Y x ∂P) - (∫ x, X x ∂P) * (∫ x, Y x ∂P) := by
  have hf : Integrable (fun x => X x * Y x - X x * (∫ y, Y y ∂P)) P :=
    hxy.sub (hx.mul_const _)
  have hg : Integrable (fun x => (∫ y, X y ∂P) * Y x -
      (∫ y, X y ∂P) * (∫ y, Y y ∂P)) P := (hy.const_mul _).sub (integrable_const _)
  simp_rw [ProbabilityTheory.covariance, sub_mul, mul_sub]
  rw [integral_sub hf hg,
    integral_sub hxy (hx.mul_const _), integral_sub (hy.const_mul _) (integrable_const _),
    integral_const_mul, integral_mul_const, integral_const, probReal_univ, one_smul]
  ring

lemma cov_bound [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : Small P B) (hq : Small Q B) (hd : 0 ≤ D)
    (h : ∀ s : List (Fin 3), s.length ≤ 3 → Matched P Q D (poly s)) :
    |cov P - cov Q| ≤ 4*D + 8*B*D := by
  have hx : Matched P Q D (fun x => x 0) := by
    rw [show (fun x : Point => x 0) = poly [0] by funext x; simp [poly]]
    exact h [0] (by decide)
  have hy := matched_square h
  have hc := matched_cubic h
  rw [cov, cov, cov_expand hx.1 hy.1 hc.1, cov_expand hx.2.1 hy.2.1 hc.2.1]
  have ha := mul_le_mul hx.2.2 (square_mean hp hy.1) (abs_nonneg _) hd
  have hb := mul_le_mul (hq 0).2.1 hy.2.2 (abs_nonneg _) ((abs_nonneg _).trans (hq 0).2.1)
  rw [← abs_mul, abs_le] at ha hb
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hc.2.2]

end TetrominoDeposition.Endgame.Three
