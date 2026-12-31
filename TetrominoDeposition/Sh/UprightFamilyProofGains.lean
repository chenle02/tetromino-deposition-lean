/-
Le Chen. BAR3 normalized family. The two missing sites and both gains in E:sh-bar-price-I7a,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFamilyProofScale

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.FamilyProof

open Graphical Bar

variable (n : Counts) (r H : Time) (l : Ordered.Offers)

variable (o : Exchange.Cut) (b L : ℝ)
local notation "A" => uprightOffers l
local notation "D" => cutData n r H l

lemma uVal_eq : uVal n edgeMarks r H A o (4*b) = 4 * (D).u o.2 b := by
  rw [uVal,arrival,four_unbot]
  rfl

lemma wVal_eq : wVal n edgeMarks r H A o (4*b) = 4 * (D).w o.2 b := by
  rw [wVal,arrival,four_unbot]
  rfl

private lemma move_eq : move = 4 * (3/4) := by norm_num [move]

private lemma compare (x y : ℝ) : (4:ℝ)*x < 4*y ↔ x < y :=
  mul_lt_mul_iff_right₀ (by norm_num)

private lemma equal (x y : ℝ) : (4:ℝ)*x = 4*y ↔ x = y :=
  mul_right_inj' (by norm_num)

lemma price_iff : 4*b ∈ priceSet move n edgeMarks r H A o ↔ b ∈ (D).prices o.2 := by
  simp only [priceSet,CutData.prices,mem_ofPred_eq,left,right,← four_coe,← four_add,
    four.lt_iff_lt,uVal_eq,wVal_eq,move_eq,← mul_add,ne_eq,equal]

lemma vacancy₀ : czVal move n edgeMarks r H A o (4*b) = ((D).vacancy o.2 b false).1 := by
  simp only [czVal,uVal_eq,wVal_eq,move_eq,← mul_add,gt_iff_lt,compare,CutData.vacancy,
    Bool.false_eq_true,ite_false]

lemma vacancy₁ : cz1Val move n edgeMarks r H A o (4*b) = ((D).vacancy o.2 b true).1 := by
  simp only [cz1Val,uVal_eq,wVal_eq,move_eq,← mul_add,gt_iff_lt,compare,CutData.vacancy,ite_true]

lemma contVal (x : ℤ) : (hMax n edgeMarks r x).unbotD 0 = 4 * ((D).cont x).unbotD 0 := by
  rw [continuation n r H l,four_unbot]

private lemma scaled_min (x y : ℝ) : min (4*x) (4*y) = 4 * min x y :=
  (mul_min_of_nonneg x y (by norm_num : (0:ℝ) ≤ 4)).symm

private lemma scaled_max (x y : ℝ) : max (4*x) (4*y) = 4 * max x y :=
  (mul_max_of_nonneg x y (by norm_num : (0:ℝ) ≤ 4)).symm

private lemma scaled_pos (x : ℝ) : max (4*x) 0 = 4 * max x 0 := by
  rw [← scaled_max, mul_zero]

private lemma scaled_abs (x y : ℝ) : |4*x| ≤ 4*y ↔ |x| ≤ y := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 4)]

/-- The pointwise formula works even at a tie. The stricter price-set
test in the target is imposed separately. -/
lemma density : priceInt stay move n edgeMarks r H A o (4*b) = 4 * (D).density o.2 b := by
  simp only [priceInt,vacancy₀,vacancy₁,uVal_eq,wVal_eq,contVal n r H l,updated]
  simp only [move_eq,
    ← mul_add,← mul_sub,scaled_min,scaled_pos]
  rfl

lemma clipped : cappedInt stay move n edgeMarks r H A o (4*L) (4*b) =
    4 * (D).clipped o.2 L b := by
  simp only [cappedInt,delta n r H l,vacancy₀,vacancy₁,uVal_eq,wVal_eq,contVal n r H l,updated,
    first n r H l,second n r H l]
  simp only [move_eq,← mul_add,← mul_sub,scaled_abs,
    scaled_min,scaled_max,scaled_pos,CutData.clipped]
  split
  · rfl
  · rw [mul_zero]

end TetrominoDeposition.Sh.Upright.FamilyProof
