/-
Le Chen. T:width-classification. A supported cell or upright bar increments just the anchor
site. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WidthClassification.Letter
public import TetrominoDeposition.Ring.Sign.Quiet

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.FiniteRing.Width

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L}

lemma pieces : ∀ g : Mark, ¬ Cell.interacting g →
    (piece g.1).card = pieceHeight g ∧ (pieceHeight g = 1 ∨ pieceHeight g = 4) := by
  unfold Cell.interacting
  decide

lemma null (hp : interactionMass μ = 0) : μ {g | Cell.interacting g} = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hp

omit [IsProbabilityMeasure P] in
lemma quiet (hp : interactionMass μ = 0) (hz : IID P (letterLaw L μ) Z) :
    ∀ᵐ ω ∂P, ∀ i, ¬ Cell.interacting (Z ω i).2 := by
  apply ae_all_iff.mpr
  intro i
  refine ((hz.2.2 i).ae_iff (p := fun a => ¬ Cell.interacting a.2)
    (measurable_of_countable _)).mpr (ae_iff_of_countable.mpr ?_)
  rintro ⟨x,g⟩ hg hi
  have h0 : μ {g} = 0 := measure_mono_null (singleton_subset_iff.mpr hi) (null hp)
  exact hg (by rw [letterLaw, ← singleton_prod_singleton, Measure.prod_prod, h0, mul_zero])

omit [NeZero L] in
lemma total (hL : 1 < L) {z : Stream L} (h : ∀ i, ¬ Cell.interacting (z i).2)
    (n : ℕ) (x : ZMod L) : height z n x = ∑ i ∈ Finset.range n, delta x (z i) := by
  induction n with
  | zero => simp [height,run]
  | succ n ih =>
    have e : height z (n+1) = launch (height z n) (z n) := by
      simp [height, run, List.range_succ]
    rw [e,Sign.quiet_launch hL (h n),ih,Finset.sum_range_succ,(pieces _ (h n)).1]
    rfl

lemma centered (hL : 1 < L) {z : Stream L} (h : ∀ i, ¬ Cell.interacting (z i).2)
    (n : ℕ) (x : ZMod L) : height z n x - mean (height z n) =
      ∑ i ∈ Finset.range n, (delta x (z i) - (pieceHeight (z i).2 : ℝ) / L) := by
  have mass (i : ℕ) : ∑ y, delta y (z i) = (pieceHeight (z i).2 : ℝ) := by
    simp [delta]
  unfold mean
  simp_rw [total hL h n]
  rw [Finset.sum_comm (s := Finset.univ),Finset.sum_sub_distrib,← Finset.sum_div]
  simp only [mass]

end TetrominoDeposition.FiniteRing.Width
