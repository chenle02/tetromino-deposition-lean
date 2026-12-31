/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.WinningMiss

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

lemma win_without_stop (hp : good p.1.1) (hrt : r ≤ T) (m : ℕ) (a b : ℝ)
    (hs : boxStop δ u r T p (readBox Λ r T p.1.1) x = 0) :
    let O := maskedHistory p (keepMask x) true
    let A := accelerated δ u r T p (readBox Λ r T p.1.1) x
    let F := markedCost u r T Λ (offBand u T a b)
    winningTotal u r T b m Λ (proposalData p x) ≤ F O + F A := by
  intro O A F
  have ho : good O.1.1 := masked_good (p:=p) hp _ _
  have hd := masked_good (p:=p) hp (keepMask x) false
  have ha : good A.1.1 := masked_good (p:=p) hp _ _
  refine (min_le_right _ _).trans ?_
  unfold F markedCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => eventUnit_split fun hw => ?_
  have hc := repeatGain Λ r T hrt u δ p hp x T ⟨hrt,le_rfl⟩ i
  exact pay_winner (O:=O) (A:=A) (D:=maskedHistory p (keepMask x) false)
    (X:=compress (keepMask x) false (extraMask x)) ho hd ha hw
    (fun hi => hc.2.1 (Or.inl hi)) (hc.2.2 hs) a

lemma win_cost (hp : good p.1.1) (hrt : r ≤ T)
    (δ : unitInterval) (u a b : ℝ) (m : ℕ) (Λ : Finset ℤ) (x : TrialField) :
    let J := readBox Λ r T p.1.1
    let O := maskedHistory p (keepMask x) true
    let A := accelerated δ u r T p J x
    let F := markedCost u r T Λ (offBand u T a b)
    winningTotal u r T b m Λ (proposalData p x) ≤
      (m:ℝ) * boxStop δ u r T p J x + F O + F A := by
  intro J O A F
  by_cases hs : boxStop δ u r T p J x = 0
  · rw [hs,mul_zero,zero_add]
    exact win_without_stop hp hrt m a b hs
  have he : boxStop δ u r T p J x = 1 := by
    unfold boxStop at hs ⊢
    split <;> simp_all
  rw [he,mul_one]
  exact (min_le_left _ _).trans ((le_add_of_nonneg_right
    (markedCost_bounds u r T Λ (offBand u T a b) O).1).trans
      (le_add_of_nonneg_right (markedCost_bounds _ _ _ _ _ _).1))

end TetrominoDeposition.Cell
