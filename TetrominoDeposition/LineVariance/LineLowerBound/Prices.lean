/-
Le Chen. L:jar-variance, T:line-variance. Apply the abstract price sum to the C13 hinge
estimate. Book, Chapter 13.
-/
module

public import TetrominoDeposition.LineVariance.LineLowerBound.VarianceTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.LineVariance.LineLowerBound

open Graphical EveryJar
open SummedGain (Difference PriceSum halfSquare price)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {t : Time}

/-- Cast the integer difference used in the single-price event. -/
def diff (N : Ω → Counts) (B : Ω → Marks) (t : Time) (d : ℤ) (ω : Ω) : ℝ :=
  (jarSlope (N ω) (B ω) t d : ℝ)

def moment (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (t : Time) (d : ℕ) : ℝ :=
  halfSquare P (diff N B t d)

omit [MeasurableSpace Ω] in
lemma diff_eq (N : Ω → Counts) (B : Ω → Marks) (t : Time) (d : ℤ) (ω : Ω) :
    diff N B t d ω =
      (lineHeight (N ω) (B ω) t 0 : ℝ) - lineHeight (N ω) (B ω) t d := by
  simp only [diff,jarSlope,Int.cast_sub,Int.cast_natCast]

lemma difference (hm : ∀ x, HeightMoments P N B t x)
    (hp : ∀ x y, HeightPairs P N B t x y) (d : ℤ) :
    Difference P (diff N B t d) := by
  have h0 := (hm 0).power 2 (by norm_num)
  have hd := (hm d).power 2 (by norm_num)
  have hx (x : ℤ) : Measurable fun ω => (lineHeight (N ω) (B ω) t x : ℝ) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (hm x).measurable
  have he : diff N B t d = fun ω =>
      (lineHeight (N ω) (B ω) t 0 : ℝ) - lineHeight (N ω) (B ω) t d :=
    funext (diff_eq N B t d)
  refine ⟨?_,ae_of_all P (fun ω => ⟨jarSlope (N ω) (B ω) t d,rfl⟩),?_,?_⟩
  · rw [he]
    exact (hx 0).sub (hx d)
  · rw [he]
    exact h0.sub hd
  · rw [he,integral_sub (h0.integrable (by norm_num)) (hd.integrable (by norm_num)),
      (hp 0 d).mean,sub_self]

omit [IsProbabilityMeasure P] in
lemma moment_bounds (hp : ∀ x y, HeightPairs P N B t x y) (d : ℕ) :
    0 ≤ moment P N B t d ∧ moment P N B t d ≤ 2 * lineVariance P N B t := by
  simp only [moment,halfSquare,diff_eq]
  exact ⟨div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
    (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((hp 0 d).square.trans_eq (by ring))⟩

omit [IsProbabilityMeasure P] in
lemma price_eq (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (t : Time) (d p : ℤ) :
    price P (diff N B t d) p = jarHinge P N B t d p := by
  simp only [price,diff,jarHinge,Int.cast_max,Int.cast_sub,Int.cast_zero]

/-- The same event E and rate r are used for every price. No
measurability assumption on E is required by the partition in C14. -/
lemma sum_prices (s : PriceSum.{u}) (hm : ∀ x, HeightMoments P N B t x)
    (hp : ∀ x y, HeightPairs P N B t x y) (d : ℕ) (E : Set Ω) (r : ℝ)
    (h : ∀ p : ℤ, r * P.real {ω | jarSlope (N ω) (B ω) t d = p ∧ ω ∈ E} ≤
      jarHinge P N B t (d+1) p - jarHinge P N B t d p) :
    r * P.real E ≤ moment P N B t (d+1) - moment P N B t d := by
  apply s.gain Ω P _ _ (difference hm hp d) (difference hm hp ((d+1 : ℕ) : ℤ)) E r
  intro p
  rw [price_eq, price_eq, Nat.cast_add, Nat.cast_one]
  simpa only [diff,Int.cast_inj] using h p

end TetrominoDeposition.LineVariance.LineLowerBound
