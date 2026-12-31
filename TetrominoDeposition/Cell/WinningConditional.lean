/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.WinningTerm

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

lemma win_given_path (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (ha : 0 < α) (hβ : β = 0 ∨ (β:ℝ) = 1/2) (hrt : r ≤ T)
    (hb : 0 ≤ b) (hs : 16*(1+b) ≤ (δ:ℝ) * matchRate α * ((T:ℝ)-r))
    (ho : good O.1.1) (hm : allowedMarks α β O)
    (u : ℝ) (m : ℕ) (Λ : Finset ℤ)
    (hd : (descendants u r T O).Finite ∧ OrdConnected (descendants u r T O)) :
    3/4 * fitTotal u r T m Λ O ≤ markedCost u r T Λ (noRecent r T) O +
      ∫ z, winningTotal u r T b m Λ (repeatAgainst (parentRecord N B R) O z)
        ∂P.prod (coinLaw δ) := by
  have hw (z : Ω × Bits) : winningTotal u r T b m Λ (repeatAgainst (parentRecord N B R) O z) =
      ∑ i ∈ Λ, winTerm (parentRecord N B R) O u r T b m Λ i z :=
    winningTotal_eq (p:=repeatAgainst (parentRecord N B R) O z)
      (fitTotal_bounds ho hd.1 hd.2 m Λ).2 b
  simp_rw [hw]
  rw [integral_finsetSum _ (fun i _ => winTerm_int (parentRecord_meas h hr) O δ _ _ _ _ _ _ i),
    markedCost,← Finset.sum_add_distrib,fitTotal,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => winTerm_lower h hr ha hβ hrt hb hs ho hm u m Λ i

def repeatCopies (H : Ω → ParentHistory) (z : Ω × Ω × Bits) : RepeatInput :=
  repeatAgainst H (H z.1) z.2

lemma repeatCopies_meas {H : Ω → ParentHistory} (mh : Measurable H) :
    Measurable (repeatCopies H) :=
  ((mh.comp measurable_fst).prodMk (mh.comp measurable_snd.fst)).prodMk measurable_snd.snd

lemma fitTotal_int (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (u : ℝ) (r T : Time) (m : ℕ) (Λ : Finset ℤ) :
    Integrable (fun ω => fitTotal u r T m Λ (parentRecord N B R ω)) P := by
  unfold fitTotal
  exact integrable_finsetSum _ fun i _ =>
    eventUnit_int ((fitting_meas u r T m Λ i).preimage (parentRecord_meas h hr))

end TetrominoDeposition.Cell
