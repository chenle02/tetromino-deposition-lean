/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.WinningCost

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

variable {p : ParentHistory} {x : TrialField}

variable {η : ℝ}

lemma win_upper (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (hrt : r ≤ T) (hη : P.real {ω | lineValue u (parentRecord N B R ω) T 0 ∉ Icc a (a+b)} ≤ η)
    (δ : unitInterval) (m : ℕ) (Λ : Finset ℤ) :
    (∫ z, winningTotal u r T b m Λ (repeatCandidate (parentRecord N B R) z)
      ∂P.prod (fieldLaw δ)) ≤ (m:ℝ) * (96*(δ:ℝ)^2*((T:ℝ)-r)) + 5*η := by
  let H := parentRecord N B R
  let Q := P.prod (fieldLaw δ)
  let J := fun ω => readBox Λ r T (N ω)
  let S := fun z : Ω × TrialField => boxStop δ u r T (H z.1) (J z.1) z.2
  let A := fun z : Ω × TrialField => accelerated δ u r T (H z.1) (J z.1) z.2
  let O := fun z => (splitPair H z).1
  let F := markedCost u r T Λ (offBand u T a b)
  have mf : Measurable F := markedCost_meas _ _ _ _ (offBand_meas _ _ _ _)
  have hf (p) : 0 ≤ F p ∧ F p ≤ (Λ.card : ℝ) := markedCost_bounds _ _ _ _ _ _
  have hd : IdentDistrib O H Q P := ordinary_distribution h hr δ
  have ho : Integrable (F ∘ O) Q := bounded_test hd.aemeasurable_fst mf hf
  obtain ⟨_,_,hs,hc,_,he⟩ := clockApplication.2 Λ r T hrt u α β δ Ω P N B R h hr
  have hs' : Integrable S Q := hs
  obtain ⟨ha,ha'⟩ := he _ _ mf hf
  have ha₀ : Integrable (F ∘ A) Q := ha
  have h₁ : (∫ z, (F ∘ O) z ∂Q) ≤ η :=
    (hd.comp mf).integral_eq.trans_le ((offBand_cost h hr u r T Λ a b).trans hη)
  have h₂ : (∫ z, (F ∘ A) z ∂Q) ≤ 4*η :=
    ha'.trans (mul_le_mul_of_nonneg_left ((offBand_cost h hr u r T Λ a b).trans hη)
      (by norm_num))
  have h₃ : (∫ z, S z ∂Q) ≤ 96*(δ:ℝ)^2*((T:ℝ)-r) := hc
  refine le_trans (integral_mono_ae (win_integrable h hr δ u r T b m Λ)
    (((hs'.const_mul (m:ℝ)).add ho).add ha₀) ?_) ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good h.1).2] with z hz
    exact win_cost (p:=H z.1) hz hrt δ u a b m Λ z.2
  · rw [integral_add' ((hs'.const_mul _).add ho) ha₀,integral_add' (hs'.const_mul _) ho,
      integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]

end TetrominoDeposition.Cell
