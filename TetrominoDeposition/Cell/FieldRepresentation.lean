/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.TrialCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J A D : List Slot} {z : Slot} {Λ : Finset ℤ}
  {x : TrialField} {δ : unitInterval}

lemma trial_output (hd : J.Nodup) (u : ℝ) (r T : Time)
    (δ : unitInterval) (p : ParentHistory) (x : TrialField) :
    let K := exteriorMask J (keepMask x)
    let O := run δ false (J.map (slotRule u r T p J K)) initial (J.map x)
    writeMask J K O.past.reverse = keepMask x := by
  intro K O
  have he : O.past.reverse = J.map (keepMask x) := by
    unfold O
    rw [ordinary_bits _ _ (by simp)]
    simp [initial,keepMask,Function.comp_def]
  rw [he]
  exact rewrite_mask hd _

lemma box_representation (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (G : Bits → ℝ) (hg : ∀ K, 0 ≤ G K) :
    Represents δ J (G ∘ keepMask) (G ∘ changedMask δ u r T p J)
      (fun x => (eligibleCount u r T p J (keepMask x) : ℝ)) (boxStop δ u r T p J) := by
  intro x
  let K := exteriorMask J (keepMask x)
  let L := J.map (slotRule u r T p J K)
  have hl : L.length = J.length := List.length_map _
  refine ⟨L,fun y => G (writeMask J K y.past.reverse),hl,?_⟩
  intro l hn a o y
  have h₁ : exteriorMask J (keepMask y) = K := fill_exterior J x l
  have h₂ : J.map y = l := fill_in h.distinct x l (hn.trans hl)
  have h₃ : decision δ u r T p J y = a := by rw [decision,h₁,h₂]
  have h₄ := trial_output h.distinct u r T δ p y
  have h₅ := ordinary_eligible h hp δ u y
  dsimp only at h₄ h₅
  rw [h₁,h₂] at h₄ h₅
  refine ⟨hg _,congrArg G h₄.symm,?_,congrArg Nat.cast h₅.symm,?_⟩
  · simp only [Function.comp_apply,changedMask,h₁,h₃]
  · simp only [boxStop,h₃]

end TetrominoDeposition.Cell
