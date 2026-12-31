/-
Le Chen. Removing exits from a finite comparison on the line. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.MaximumMoments
public import TetrominoDeposition.Cell.PriceGainClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {n : Counts} {B : Bits} {t : Time} {i j y : ℤ} {p : Race}
  {u a b : ℝ} {w : List Launch} {q k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

def pricePower (y : ℤ) (u b : ℝ) (t : Time) (q : ℕ) (k : ℕ) (n : Counts) (B : Bits) :=
  priced (y+1) u 0 (shiftedBox y u b t q n B) ^ k

lemma shifted_moment (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u b : ℝ)
    (q k : ℕ) :
    Integrable (fun ω => pricePower y u b t q k (N ω) (M ω)) P ∧
    (∫ ω, pricePower y u b t q k (N ω) (M ω) ∂P) ≤
      ∫ ω, fullPrice (y+1) u 0 t (N ω) (M ω) ^ k ∂P := by
  let R := fun ω => priced (y+1) u 0 (fullBox t q (N ω) (M ω)) ^ k
  have hd := supplied_law h (-q : ℤ) (2*q+2) (runPair y u b) t
    (fun w => priced (y+1) u 0 w ^ k)
  have hi := full_moment h t (y+1) u 0 k
  have hb : ∀ᵐ ω ∂P, R ω ≤ fullPrice (y+1) u 0 t (N ω) (M ω) ^ k := by
    filter_upwards [search_event h.1] with ω hw
    have hr := ((pairedWords.{0} (-q : ℤ) (2*q+2) t).1 (N ω) hw.1.1 (M ω)).1
    exact pow_le_pow_left₀ (price_nonneg _ _ _ _) (hr.price_le hw.1 _ _ _) k
  have hj : Integrable R P := by
    refine hi.mono' hd.aemeasurable_snd.aestronglyMeasurable ?_
    filter_upwards [hb] with ω hω
    exact (Real.norm_of_nonneg (pow_nonneg (price_nonneg _ _ _ _) k)).trans_le hω
  exact ⟨hd.integrable_iff.mpr hj,hd.integral_eq.trans_le (integral_mono_ae hj hi hb)⟩

lemma price_ge (w : List Letter) (y : ℤ) (u b : ℝ) :
    b ≤ priced y u b w := by
  have h := subword_row (List.nil_sublist w) (fun j => u*(j:ℝ)) y
  apply le_max_of_le_right
  exact le_add_of_nonneg_left (sub_nonneg.mpr h)

lemma gain_le_zero_price (y : ℤ) (u b : ℝ) (w v : List Letter) :
    priced (y+1) u b w - priced y u b v ≤ priced (y+1) u 0 w := by
  have hg := price_nonneg v y u b
  have hb := price_ge v y u b
  rw [sub_le_iff_le_add]
  have h (x z : ℝ) : max x (z+b) ≤ max x (z+0) + priced y u b v :=
    max_le ((le_max_left _ _).trans (le_add_of_nonneg_right hg))
      (add_le_add ((le_of_eq (add_zero z).symm).trans (le_max_right _ _)) hb)
  exact h _ _

lemma gain_moment (h : MarkedClocks α P N M) (t : Time) (hy : 1 ≤ y) (u b : ℝ)
    (q k : ℕ) :
    Integrable (fun ω => boxGain y u b t q (N ω) (M ω) ^ k) P ∧
    (∫ ω, boxGain y u b t q (N ω) (M ω) ^ k ∂P) ≤
      ∫ ω, fullPrice (y+1) u 0 t (N ω) (M ω) ^ k ∂P := by
  obtain ⟨hi,he⟩ := shifted_moment h t y u b q k
  have hb (ω : Ω) : boxGain y u b t q (N ω) (M ω) ^ k ≤ pricePower y u b t q k (N ω) (M ω) :=
    pow_le_pow_left₀ (gain_nonneg hy _ _ _ _ _) (gain_le_zero_price _ _ _ _ _) k
  have hj : Integrable (fun ω => boxGain y u b t q (N ω) (M ω) ^ k) P := by
    have hg := ((box_gain_avg h t hy u b).1 q).1
    refine hi.mono' (hg.aemeasurable.pow_const k).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω =>
      (Real.norm_of_nonneg (pow_nonneg (gain_nonneg hy _ _ _ _ _) k)).trans_le (hb ω)
  exact ⟨hj,(integral_mono hj hi hb).trans he⟩

end Competition

end TetrominoDeposition.Cell
