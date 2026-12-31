/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.MeetingHits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i y : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

lemma markedCost_mean (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) (Λ : Finset ℤ) (he : ∀ i, MeasurableSet (E i))
    (hs : ∀ i, ∀ᵐ ω ∂P, parentRecord N B R ω ∈ E i ↔
      moveHistory i (parentRecord N B R ω) ∈ E 0) :
    (∫ ω, markedCost u r T Λ E (parentRecord N B R ω) ∂P) ≤
      P.real {ω | parentRecord N B R ω ∈ E 0} := by
  let H := parentRecord N B R
  let U := (E 0).indicator (fun _ => (1:ℝ≥0∞))
  have mu : Measurable U := measurable_const.indicator (he 0)
  have mh := parentRecord_meas h hr
  have me : MeasurableSet {ω | H ω ∈ E 0} := mh (he 0)
  have hi : (∫⁻ ω, incoming u r T U (H ω) ∂P) = P {ω | H ω ∈ E 0} := by
    rw [incoming_mass h hr mu u r T,← lintegral_indicator_one me]
    exact lintegral_congr fun ω => by simp [U,H,indicator]
  have hn : 0 ≤ᵐ[P] fun ω => markedCost u r T Λ E (H ω) :=
    Eventually.of_forall fun _ => (markedCost_bounds _ _ _ _ _ _).1
  rw [integral_eq_lintegral_of_nonneg_ae hn
    ((markedCost_meas u r T Λ he).comp mh).aestronglyMeasurable,measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine le_trans ?_ hi.le
  apply lintegral_mono_ae
  filter_upwards [(depth_and_good h.1).2,ae_all_iff.mpr hs] with ω hw ht
  have hx := readAncestor_eq (p:=H ω) hw u r T
  unfold markedCost incoming
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (eventUnit_bounds _).1)]
  refine le_trans (Finset.sum_le_sum ?_) (sum_le_tsum Λ)
  intro i _
  rw [hx]
  have eq : H ω ∈ E i ↔ moveHistory i (H ω) ∈ E 0 := ht i
  simp only [U,indicator,descendants,mem_ofPred_eq,eventUnit,eq]
  by_cases ha : ancestor u r T (H ω) i = 0
  · by_cases hb : moveHistory i (H ω) ∈ E 0 <;> simp [ha,hb]
  simp [ha]

lemma offBand_cost (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) (Λ : Finset ℤ) (a b : ℝ) :
    (∫ ω, markedCost u r T Λ (offBand u T a b) (parentRecord N B R ω) ∂P) ≤
      P.real {ω | lineValue u (parentRecord N B R ω) T 0 ∉ Icc a (a+b)} := by
  simpa only [offBand_zero] using markedCost_mean h hr u r T Λ
    (offBand_meas u T a b) (offBand_shift h R u T a b)

end TetrominoDeposition.Cell
