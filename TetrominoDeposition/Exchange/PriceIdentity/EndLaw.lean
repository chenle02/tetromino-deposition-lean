/-
Le Chen. The two end values of the translated maximum in line scores, and the law of the end
value at the start: after a translation by one it is the experiment at j+1.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.EndValue
public import TetrominoDeposition.Exchange.PriceIdentity.PriceTotal
public import TetrominoDeposition.Exchange.PriceIdentity.SpatialShift
public import TetrominoDeposition.Exchange.PriceIdentity.SqRhs
public import TetrominoDeposition.Exchange.PriceIdentity.OfferedBridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

section Pathwise

variable {n : Counts} {b : Bits} {hor : Time} {A : Finset ℤ}

/-- The maximum over the list of an experiment is the offered maximum. -/
lemma sup_experiment (hA : A.Nonempty) (f h : ℤ → ℝ) (j : ℤ) :
    Finset.univ.sup (fun k : Fin (Gaussian.FlatSide.experiment A hA f j).size =>
      (((Gaussian.FlatSide.experiment A hA f j).offer k : ℝ) : WithBot ℝ) +
        ((h ((Gaussian.FlatSide.experiment A hA f j).site k) : ℝ) : WithBot ℝ)) =
      ((Gaussian.offered A hA f h : ℝ) : WithBot ℝ) := by
  have ho : Gaussian.offered A hA f h = A.sup' hA (fun i => h i + f i) := rfl
  rw [ho]
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    have hm : (Gaussian.FlatSide.experiment A hA f j).site k ∈ A := (A.orderIsoOfFin rfl k).2
    have := Finset.le_sup' (fun i => h i + f i) hm
    rw [← WithBot.coe_add, WithBot.coe_le_coe, add_comm]
    exact this
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hA (fun i => h i + f i)
    rw [he]
    let k : Fin A.card := (A.orderIsoOfFin rfl).symm ⟨i, hi⟩
    have hk : (A.orderIsoOfFin rfl k).val = i := by simp [k]
    have := Finset.le_sup (f := fun k : Fin (Gaussian.FlatSide.experiment A hA f j).size =>
      (((Gaussian.FlatSide.experiment A hA f j).offer k : ℝ) : WithBot ℝ) +
        ((h ((Gaussian.FlatSide.experiment A hA f j).site k) : ℝ) : WithBot ℝ))
      (Finset.mem_univ k)
    refine le_trans (le_of_eq ?_) this
    change ((h i + f i : ℝ) : WithBot ℝ) =
      ((f (A.orderIsoOfFin rfl k).val : ℝ) : WithBot ℝ) + ((h (A.orderIsoOfFin rfl k).val : ℝ) : WithBot ℝ)
    rw [hk, ← WithBot.coe_add, add_comm]

lemma max_sub_split (a c p : ℝ) : max a (c + p) = c + p + max (a - c - p) 0 := by
  rcases le_total a (c + p) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith)]; ring

/-- The change of the translated maximum from one end to the other is a change of positive parts. -/
lemma gBase_change (hn : good n) (hA : A.Nonempty) (f : ℤ → ℝ) {j : ℤ} (hj : ∀ i ∈ A, i < j) (bp : ℝ) :
    gBase n b hor hor (Gaussian.FlatSide.experiment A hA f j) bp -
        gBase n b 0 hor (Gaussian.FlatSide.experiment A hA f j) bp =
      max (Gaussian.offered A hA f
          (fun i => lineScore n (marks b) (i - 1) (initialWindow hor) .output 0) -
        lineScore n (marks b) j (initialWindow hor) .output 0 - bp) 0 -
      max (Gaussian.offered A hA f
          (fun i => lineScore n (marks b) i (initialWindow hor) .output 0) -
        lineScore n (marks b) j (initialWindow hor) .output 0 - bp) 0 := by
  have hs : ∀ k : Fin (Gaussian.FlatSide.experiment A hA f j).size,
      (Gaussian.FlatSide.experiment A hA f j).site k < (Gaussian.FlatSide.experiment A hA f j).j :=
    fun k => hj _ (A.orderIsoOfFin rfl k).2
  have hJ : PriceSample.mJBot n b hor (Gaussian.FlatSide.experiment A hA f j) =
      ((lineScore n (marks b) j (initialWindow hor) .output 0 : ℝ) : WithBot ℝ) :=
    sMax_eq_lineScore_coe hn j
  have h0 : PriceSample.mABot n b hor (Gaussian.FlatSide.experiment A hA f j) =
      ((Gaussian.offered A hA f
        (fun i => lineScore n (marks b) i (initialWindow hor) .output 0) : ℝ) : WithBot ℝ) := by
    rw [← sup_experiment hA f _ j]
    exact Finset.sup_congr rfl fun k _ => by rw [sMax_eq_lineScore_coe hn]
  have h1 : mALeft n b hor (Gaussian.FlatSide.experiment A hA f j) =
      ((Gaussian.offered A hA f
        (fun i => lineScore n (marks b) (i - 1) (initialWindow hor) .output 0) : ℝ) : WithBot ℝ) := by
    rw [← sup_experiment hA f _ j]
    exact Finset.sup_congr rfl fun k _ => by rw [sMax_eq_lineScore_coe hn]
  unfold gBase
  rw [gBot_hor hn hs, gBot_zero hn, hJ, h0, h1, ← WithBot.coe_add, ← WithBot.coe_max,
    ← WithBot.coe_max, WithBot.unbotD_coe, WithBot.unbotD_coe, max_sub_split, max_sub_split]
  ring

end Pathwise

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Bits} {A : Finset ℤ}

/-- The offered maximum with the starts moved by `e`, minus the score at `c`, on the input. -/
def gapAt (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (r : Time) (e c : ℤ) (p : Counts × Bits) : ℝ :=
  Gaussian.offered A hA f (fun i => scoreR p.1 p.2 r (i + e)) - scoreR p.1 p.2 r c

lemma gapAt_meas (hA : A.Nonempty) (f : ℤ → ℝ) (r : Time) (e c : ℤ) :
    Measurable (gapAt A hA f r e c) :=
  ((Gaussian.FlatProof.offered_measurable hA f).comp
    (Measurable.of_eval fun i => scoreR_meas r (i + e))).sub (scoreR_meas r c)

omit [IsProbabilityMeasure P] in
lemma input_meas (hMC : MarkedClocks α P N B) : Measurable fun ω => (N ω, B ω) :=
  hMC.1.1.prodMk hMC.2.1

lemma gapAt_ae (hMC : MarkedClocks α P N B) (hA : A.Nonempty) (f : ℤ → ℝ) (r : Time) (e c : ℤ) :
    ∀ᵐ ω ∂P, gapAt A hA f r e c (N ω, B ω) =
      Gaussian.offered A hA f
        (fun i => lineScore (N ω) (marks (B ω)) (i + e) (initialWindow r) .output 0) -
      lineScore (N ω) (marks (B ω)) c (initialWindow r) .output 0 := by
  filter_upwards [search_event hMC.1] with ω hw
  simp only [gapAt, scoreR_eq_lineScore hw.1 hw.2]

/-- Translation by one: the starts moved to the left against j have the law of the
starts in place against j+1. -/
lemma gapAt_law (hMC : MarkedClocks α P N B) (hA : A.Nonempty) (f : ℤ → ℝ) (r : Time) (j : ℤ) :
    IdentDistrib (fun ω => gapAt A hA f r (-1) j (N ω, B ω))
      (fun ω => gapAt A hA f r 0 (j + 1) (N ω, B ω)) P P := by
  have hs := Cell.shifted_inputs hMC 1
  have h := (Cell.input_law hMC hs).comp (gapAt_meas hA f r (-1) j)
  refine h.trans (IdentDistrib.of_ae_eq
    ((gapAt_meas hA f r (-1) j).comp (input_meas hs)).aemeasurable ?_)
  filter_upwards [search_event hMC.1, search_event hs.1] with ω h1 h2
  have hsc (i : ℤ) : scoreR (shift 1 (N ω)) (B ω ∘ bitShift 1) r i =
      scoreR (N ω) (B ω) r (i + 1) := by
    rw [scoreR_eq_lineScore h2.1 h2.2, scoreR_eq_lineScore h1.1 h1.2, marks_bitShift_eq]
    exact lineScore_shift_eq h1.1 h1.2 h2.1 h2.2
  simp only [Function.comp_apply, gapAt, hsc, neg_add_cancel_right, add_zero]

lemma gapAt_sq (hMC : MarkedClocks α P N B) (hA : A.Nonempty) (f : ℤ → ℝ) (r : Time) (c : ℤ) :
    Integrable (fun ω => gapAt A hA f r 0 c (N ω, B ω) ^ 2) P := by
  refine (prices_rhs_sq_integrable hMC r hA f c).congr ?_
  filter_upwards [gapAt_ae hMC hA f r 0 c] with ω h
  rw [h]
  simp only [add_zero]

lemma scoreR_integrable (hMC : MarkedClocks α P N B) (r : Time) (c : ℤ) :
    Integrable (fun ω => scoreR (N ω) (B ω) r c) P := by
  have hm : Measurable (fun ω => scoreR (N ω) (B ω) r c) :=
    Measurable.comp (g := fun p : Counts × Bits => scoreR p.1 p.2 r c)
      (f := fun ω => (N ω, B ω)) (scoreR_meas r c) (input_meas hMC)
  have h2 : Integrable (fun ω => scoreR (N ω) (B ω) r c ^ 2) P := by
    refine (lineScore_sq_integrable (cell_inputs hMC) c (initialWindow r) .output 0).congr ?_
    filter_upwards [search_event hMC.1] with ω hw
    have he : (marks ∘ B) ω = marks (B ω) := rfl
    rw [scoreR_eq_lineScore hw.1 hw.2, he]
  exact integrable_of_sq hm h2

/-- The gap to j+1 and the gap to j have one mean. -/
lemma gapAt_mean (hMC : MarkedClocks α P N B) (hA : A.Nonempty) (f : ℤ → ℝ) (r : Time) (j : ℤ) :
    ∫ ω, gapAt A hA f r 0 j (N ω, B ω) ∂P = ∫ ω, gapAt A hA f r 0 (j + 1) (N ω, B ω) ∂P := by
  have hs := Cell.shifted_inputs hMC 1
  have hone : ∫ ω, scoreR (N ω) (B ω) r j ∂P = ∫ ω, scoreR (N ω) (B ω) r (j + 1) ∂P := by
    rw [integral_pair_shift_eq hMC 1 (fun p => scoreR p.1 p.2 r j) (scoreR_meas r j)]
    refine integral_congr_ae ?_
    filter_upwards [search_event hMC.1, search_event hs.1] with ω h1 h2
    rw [scoreR_eq_lineScore h2.1 h2.2, scoreR_eq_lineScore h1.1 h1.2, marks_bitShift_eq]
    exact lineScore_shift_eq h1.1 h1.2 h2.1 h2.2
  have hgi : Integrable (fun ω => gapAt A hA f r 0 j (N ω, B ω)) P := integrable_of_sq ((gapAt_meas hA f r 0 j).comp (input_meas hMC)) (gapAt_sq hMC hA f r j)
  have he (ω : Ω) : gapAt A hA f r 0 (j + 1) (N ω, B ω) =
      gapAt A hA f r 0 j (N ω, B ω) +
        (scoreR (N ω) (B ω) r j - scoreR (N ω) (B ω) r (j + 1)) := by
    simp only [gapAt]; ring
  simp only [he]
  have hd : Integrable (fun ω => scoreR (N ω) (B ω) r j - scoreR (N ω) (B ω) r (j + 1)) P :=
    (scoreR_integrable hMC r j).sub (scoreR_integrable hMC r (j + 1))
  rw [integral_add hgi hd, integral_sub (scoreR_integrable hMC r j) (scoreR_integrable hMC r (j + 1)),
    hone, sub_self, add_zero]

/-- Total mass over the prices of the mean change of the translated maximum. -/
theorem gBase_total (hMC : MarkedClocks α P N B) (hor : Time) (hA : A.Nonempty) (f : ℤ → ℝ)
    {j : ℤ} (hj : ∀ i ∈ A, i < j) {Φ : ℝ → ℝ≥0∞}
    (hΦ : ∀ᵐ bp : ℝ,
      0 ≤ ∫ ω, (gBase (N ω) (B ω) hor hor (Gaussian.FlatSide.experiment A hA f j) bp -
        gBase (N ω) (B ω) 0 hor (Gaussian.FlatSide.experiment A hA f j) bp) ∂P ∧
      Φ bp = ENNReal.ofReal
        (∫ ω, (gBase (N ω) (B ω) hor hor (Gaussian.FlatSide.experiment A hA f j) bp -
          gBase (N ω) (B ω) 0 hor (Gaussian.FlatSide.experiment A hA f j) bp) ∂P)) :
    0 ≤ (1/2 : ℝ) * (
      (∫ ω, (Gaussian.offered A hA f
          (fun i => lineScore (N ω) (marks (B ω)) i (initialWindow hor) .output 0) -
        lineScore (N ω) (marks (B ω)) (j+1) (initialWindow hor) .output 0) ^ 2 ∂P) -
      (∫ ω, (Gaussian.offered A hA f
          (fun i => lineScore (N ω) (marks (B ω)) i (initialWindow hor) .output 0) -
        lineScore (N ω) (marks (B ω)) j (initialWindow hor) .output 0) ^ 2 ∂P)) ∧
    ∫⁻ bp, Φ bp = ENNReal.ofReal ((1/2 : ℝ) * (
      (∫ ω, (Gaussian.offered A hA f
          (fun i => lineScore (N ω) (marks (B ω)) i (initialWindow hor) .output 0) -
        lineScore (N ω) (marks (B ω)) (j+1) (initialWindow hor) .output 0) ^ 2 ∂P) -
      (∫ ω, (Gaussian.offered A hA f
          (fun i => lineScore (N ω) (marks (B ω)) i (initialWindow hor) .output 0) -
        lineScore (N ω) (marks (B ω)) j (initialWindow hor) .output 0) ^ 2 ∂P))) := by
  let X : Ω → ℝ := fun ω => gapAt A hA f hor 0 j (N ω, B ω)
  let Y : Ω → ℝ := fun ω => gapAt A hA f hor (-1) j (N ω, B ω)
  have hX : Measurable X := (gapAt_meas hA f hor 0 j).comp (input_meas hMC)
  have hY : Measurable Y := (gapAt_meas hA f hor (-1) j).comp (input_meas hMC)
  have hlaw := gapAt_law hMC hA f hor j
  have hlaw2 : IdentDistrib (fun ω => Y ω ^ 2)
      (fun ω => gapAt A hA f hor 0 (j + 1) (N ω, B ω) ^ 2) P P :=
    hlaw.comp (measurable_id.pow_const 2)
  have hY2 : Integrable (fun ω => Y ω ^ 2) P := hlaw2.integrable_iff.2 (gapAt_sq hMC hA f hor (j + 1))
  have hm : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P :=
    (gapAt_mean hMC hA f hor j).trans hlaw.integral_eq.symm
  have hchange (bp : ℝ) :
      ∫ ω, (gBase (N ω) (B ω) hor hor (Gaussian.FlatSide.experiment A hA f j) bp -
        gBase (N ω) (B ω) 0 hor (Gaussian.FlatSide.experiment A hA f j) bp) ∂P =
      ∫ ω, (max (Y ω - bp) 0 - max (X ω - bp) 0) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [search_event hMC.1, gapAt_ae hMC hA f hor 0 j, gapAt_ae hMC hA f hor (-1) j]
      with ω hw h0 h1
    rw [gBase_change hw.1 hA f hj]
    simp only [X, Y, h0, h1, add_zero, ← sub_eq_add_neg]
  simp only [hchange] at hΦ
  have htot := price_total hX hY (gapAt_sq hMC hA f hor j) hY2 hm hΦ
  have hback (c : ℤ) : ∫ ω, gapAt A hA f hor 0 c (N ω, B ω) ^ 2 ∂P =
      ∫ ω, (Gaussian.offered A hA f
          (fun i => lineScore (N ω) (marks (B ω)) i (initialWindow hor) .output 0) -
        lineScore (N ω) (marks (B ω)) c (initialWindow hor) .output 0) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [gapAt_ae hMC hA f hor 0 c] with ω h
    rw [h]
    simp only [add_zero]
  have hYv := hlaw2.integral_eq.trans (hback (j + 1))
  have hXv : ∫ ω, X ω ^ 2 ∂P = _ := hback j
  rw [hYv, hXv] at htot
  exact htot

end Law

end TetrominoDeposition.Exchange.PriceIdentity
