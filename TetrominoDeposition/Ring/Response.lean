/-
Le Chen. Testing the centred output equals testing the change caused by one launch. Book,
Chapter 6.
-/
module

public import TetrominoDeposition.Ring.TestColumns

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L}

def deletedGain (Z : Ω → Stream L) (n j : ℕ) (ω : Ω) :=
  height (Z ω) n - height (eraseRank j (Z ω)) (n-1)

lemma height_columns (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (n : ℕ) :
    L2Columns P (fun ω => height (Z ω) n) :=
  (statistics_fixed (wordDynamics ha.1) ha h n).2.2.1

lemma centered_columns (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (n : ℕ) :
    L2Columns P (centeredHeight Z n) :=
  fun x => (height_columns ha h n x).sub
    (statistics_fixed (wordDynamics ha.1) ha h n).2.2.2.1

lemma gain_columns (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (n j : ℕ) :
    L2Columns P (deletedGain Z n j) :=
  fun x => (height_columns ha h n x).sub (height_columns ha (h.eraseRank j) (n-1) x)

omit [IsProbabilityMeasure P] in
lemma integrable_dot {X Y : Ω → Surface L} (hx : L2Columns P X) (hy : L2Columns P Y) :
    Integrable (fun ω => ∑ x, X ω x * Y ω x) P :=
  integrable_finsetSum _ (f := fun x ω => X ω x * Y ω x)
    fun x _ => (hx x).integrable_mul (hy x)

lemma response (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (n j : ℕ)
    {φ : ColumnTest L} (hc : CenteredTest φ) :
    dotMean P (centeredHeight Z n) (tested Z j φ) =
      dotMean P (deletedGain Z n j) (tested Z j φ) := by
  let H := fun ω => height (Z ω) n
  let Y := fun ω => height (eraseRank j (Z ω)) (n-1)
  have hY : L2Columns P Y := height_columns ha (h.eraseRank j) (n-1)
  have my : Measurable (fun z : Stream L => height z (n-1)) :=
    (height_meas L).comp (measurable_const.prodMk measurable_id)
  have hi : IndepFun (fun ω => Z ω j) Y P :=
    (h.erased_indep j).comp measurable_id my
  change _ = dotMean P (H-Y) (tested Z j φ)
  rw [dotMean_sub_left (height_columns ha h n) hY (test_l2 h j φ),
    test_indep_zero h hY hi hc,sub_zero]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [centeredHeight,tested,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
    hc.1,mul_zero,sub_zero]

lemma centered_norm (Z : Ω → Stream L) (P : Measure Ω) (n : ℕ) :
    dotMean P (centeredHeight Z n) (centeredHeight Z n) =
      (L : ℝ) * ∫ ω, widthSq (height (Z ω) n) ∂P := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  change _ = (L:ℝ) * widthSq (height (Z ω) n)
  rw [widthSq,mul_div_cancel₀ _ hL]
  simp only [centeredHeight,sq]

end TetrominoDeposition.Ring
