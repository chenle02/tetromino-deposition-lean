/-
Le Chen. Variance of sums over short intervals. Book L:rc-early, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.Drop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Early

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} {X : ι → Ω → ℝ}

lemma bin_drop (I : Finset ι) (hx : ∀ x, MemLp (X x) 2 P)
    {h b p : ℝ} (hb : 0 < b) (hmean : ∀ x, h+b ≤ ∫ ω, X x ω ∂P)
    {E : Set Ω} (me : MeasurableSet E) (hp : p ≤ P.real E)
    (he : ∀ ω ∈ E, ∀ x ∈ I, X x ω ≤ h) :
    p*((I.card:ℝ)*b)^2 ≤ variance (fun ω => ∑ x ∈ I, X x ω) P := by
  apply variance_of_drop (memLp_finsetSum I (fun x _ => hx x)) me hp (by positivity)
  intro ω hω
  rw [integral_finsetSum I (f := X) (fun x _ => (hx x).integrable (by norm_num))]
  calc
    (∑ x ∈ I, X x ω) + (I.card:ℝ)*b = ∑ x ∈ I, (X x ω + b) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun x hix => (add_le_add_left (he ω hω x hix) b).trans (hmean x)

/-- Keep the diagonal terms in the covariance sum for the bin totals. -/
lemma variance_bins {M : Finset ι} (hx : ∀ i ∈ M, MemLp (X i) 2 P)
    (hc : ∀ i j, 0 ≤ covariance (X i) (X j) P) :
    ∑ i ∈ M, variance (X i) P ≤ variance (fun ω => ∑ i ∈ M, X i ω) P := by
  rw [variance_fun_sum' hx]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← covariance_self (hx i hi).aemeasurable]
  exact Finset.single_le_sum (fun j _ => hc i j) hi

lemma covariance_bins (I J : Finset ι) (hx : ∀ x, MemLp (X x) 2 P)
    (hc : ∀ x y, 0 ≤ covariance (X x) (X y) P) :
    0 ≤ covariance (fun ω => ∑ x ∈ I, X x ω) (fun ω => ∑ y ∈ J, X y ω) P := by
  rw [covariance_fun_sum_fun_sum' (s := I) (t := J) (X := X) (Y := X)
    (fun x _ => hx x) (fun y _ => hx y)]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hc x y

end TetrominoDeposition.Ring.Early
