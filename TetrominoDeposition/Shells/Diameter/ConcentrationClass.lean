/-
Le Chen. Hoeffding bound for a single class of separated clock tests. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.ConcentrationCenter

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

lemma class_concentration {μ : Measure AxisZ} [IsProbabilityMeasure μ] (hμ : ClockLaw μ)
    {ι : Type} (J : Finset ι) (R : ι → Region) (E : ι → Set AxisZ)
    (hR : ∀ i ∈ J, (R i).lo < (R i).hi) (he : ∀ i ∈ J, MeasurableSet (E i))
    (hl : ∀ i ∈ J, (R i).Local (fun X => X ∈ E i))
    (ha : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (R i).apart (R j))
    {u B : ℝ} (hu : 0 < u) (hB : (J.card : ℝ) ≤ B) :
    μ.real {X | u ≤ ∑ i ∈ J, centered μ (E i) X} ≤ Real.exp (-(u^2 / (2*B))) := by
  rcases J.eq_empty_or_nonempty with h | h
  · simp [h,hu.not_ge,(Real.exp_pos _).le]
  let g (i : J) := centered μ (E i)
  have hi : iIndepFun g μ := hμ.separate J (fun i => R i) (fun i => hR _ i.property)
    (fun i j hij => ha i i.property j j.property (mt Subtype.ext hij)) g
    (fun i => measurable_centered μ (he _ i.property))
    (fun i => local_centered μ (hl _ i.property))
  have ht := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (c := fun _ => 1) (s := Finset.univ)
    (fun i _ => subgaussian_centered μ (he _ i.property)) hu.le
  have hsum (X : AxisZ) : (∑ i : J, g i X) = ∑ i ∈ J, centered μ (E i) X :=
    Finset.sum_coe_sort J (fun i => centered μ (E i) X)
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_one, NNReal.coe_natCast] at ht
  refine ht.trans (Real.exp_le_exp.mpr ?_)
  rw [neg_div]
  have hpos : (0:ℝ) < J.card := Nat.cast_pos.mpr (Finset.card_pos.mpr h)
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos two_pos hpos)
    (mul_le_mul_of_nonneg_left hB zero_le_two))

end TetrominoDeposition.Shells.Diameter
