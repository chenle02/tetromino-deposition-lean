/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.WinningConditional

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

lemma win_average (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ha : 0 < α) (hβ : β = 0 ∨ (β:ℝ) = 1/2) (hrt : r ≤ T)
    (hb : 0 ≤ b) (hs : 16*(1+b) ≤ (δ:ℝ) * matchRate α * ((T:ℝ)-r))
    (u : ℝ) (m : ℕ) (Λ : Finset ℤ) :
    let H := parentRecord N B R
    3/4 * (∫ ω, fitTotal u r T m Λ (H ω) ∂P) ≤
      Real.exp (-((T:ℝ)-(r:ℝ))/2) +
      ∫ z, winningTotal u r T b m Λ (repeatCopies H z) ∂P.prod (P.prod (coinLaw δ)) := by
  intro H
  let W := fun z => winningTotal u r T b m Λ (repeatCopies H z)
  let L := P.prod (coinLaw δ)
  let G := markedCost u r T Λ (noRecent r T)
  have mh : Measurable H := parentRecord_meas h hr
  have hi : Integrable W (P.prod L) :=
    winningTotal_int (repeatCopies_meas mh) _ _ _ _ _ _
  have hg : Integrable (G ∘ H) P :=
    bounded_test mh.aemeasurable (markedCost_meas u r T Λ (noRecent_meas r T))
      (markedCost_bounds _ _ _ _ _)
  have hp : Integrable (fun ω => 3/4 * fitTotal u r T m Λ (H ω)) P :=
    (fitTotal_int h hr u r T m Λ).const_mul _
  rw [← integral_const_mul,integral_prod _ hi]
  refine le_trans ?_ (add_le_add_left (noRecent_cost h hr u hrt Λ) _)
  change _ ≤ (∫ ω, (G ∘ H) ω ∂P) + (∫ ω, ∫ z, W (ω,z) ∂L ∂P)
  rw [← integral_add hg hi.integral_prod_left]
  apply integral_mono_ae hp (hg.add hi.integral_prod_left)
  filter_upwards [(depth_and_good h.1).2,possible_marks h hr,descendants_finite h hr u r T]
    with ω hw hm hd
  exact win_given_path (O:=H ω) h hr ha hβ hrt hb hs hw hm u m Λ hd

def repeatCandidate (H : Ω → ParentHistory) (z : Ω × TrialField) :=
  proposalData (H z.1) z.2

lemma repeat_distribution (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (δ : unitInterval) :
    let H := parentRecord N B R
    IdentDistrib (repeatCandidate H) (repeatCopies H)
      (P.prod (fieldLaw δ)) (P.prod (P.prod (coinLaw δ))) := by
  intro H
  let μ := P.map H
  have mh : Measurable H := parentRecord_meas h hr
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    mh.aemeasurable).mpr inferInstance
  have mp : MeasurePreserving H P μ := ⟨mh,rfl⟩
  have he : MeasurePreserving (repeatCopies H) (P.prod (P.prod (coinLaw δ)))
      ((μ.prod μ).prod (coinLaw δ)) :=
    (left_assoc μ μ (coinLaw δ)).comp (mp.prod (mp.prod (MeasurePreserving.id (coinLaw δ))))
  have hd : MeasurePreserving (repeatCandidate H) (P.prod (fieldLaw δ))
      ((μ.prod μ).prod (coinLaw δ)) := proposalLaw α β δ Ω P N B R h hr
  exact ⟨hd.measurable.aemeasurable,he.measurable.aemeasurable,hd.map_eq.trans he.map_eq.symm⟩

end TetrominoDeposition.Cell
