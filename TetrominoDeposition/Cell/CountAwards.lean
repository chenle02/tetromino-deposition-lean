/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.GapChoice
public import Mathlib.Data.Finset.Max
public import TetrominoDeposition.Cell.AnchorStay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D p : ParentHistory} {n : Counts} {C : Parents}
  {u : ℝ} {r v t T : Time} {w : Set Time} {y i j : ℤ} {z : Slot} {l m : List Slot}

variable {A : ParentHistory} {s a b : Time} {e d : Bool} {c : ℤ}

variable {Λ : Finset ℤ} {x : TrialField} {δ : unitInterval} {J F G : List Slot}
  {K M X : Bits}

/-- Use the chosen input at the earliest matching launch, then stay
until and including the ordinary launch at v. -/
lemma count_awards (ha : good A.1.1) (u : ℝ) (hc : c ∈ readers (cell e))
    (f : ℕ → Time) (F : Finset ℕ) (hf : StrictMonoOn f (F : Set ℕ))
    (hsv : s < v) (hr : ring A.1.1 i v) (he : A.1.2 (slotAt A.1.1 i v) = e)
    (hk : ∀ k ∈ F, f k ∈ Ioo s v ∧ ring A.1.1 i (f k) ∧ A.1.2 (slotAt A.1.1 i (f k)) = e) :
    lineValue u A s (i+c) + (if c = 0 then 1 else 0) + (F.card : ℝ) ≤ lineValue u A v i := by
  induction F using Finset.induction_on_max generalizing v with
  | empty =>
    rw [Finset.card_empty,Nat.cast_zero,add_zero]
    exact (add_le_add_left (line_prior ha u _ hsv) _).trans (line_offer ha hr he u hc)
  | insert k F hlt ih =>
    have hkm : k ∈ insert k F := Finset.mem_insert_self _ _
    have hsub : (F : Set ℕ) ⊆ ↑(insert k F : Finset ℕ) := fun _ h => Finset.mem_insert_of_mem h
    obtain ⟨hkv,hkr,hke⟩ := hk k hkm
    have h₁ := ih (hf.mono hsub) hkv.1 hkr hke (fun j hj =>
      let h := hk j (hsub hj)
      ⟨⟨h.1.1,hf (hsub hj) hkm (hlt _ hj)⟩,h.2⟩)
    rw [Finset.card_insert_of_notMem (fun h => lt_irrefl _ (hlt k h)),
      Nat.cast_add,Nat.cast_one,← add_assoc]
    exact (add_le_add_left (h₁.trans (line_prior ha u _ hkv.2)) _).trans (line_stay ha hr u)

lemma AcceptsRepeats.awards (h : AcceptsRepeats u r T Λ O A D X)
    (hi : i ∈ Λ) (hs : r ≤ s) (hsv : s < v) (hv : v ≤ T) (hr : ring O.1.1 i v)
    (hz : z = slotAt O.1.1 i v)
    (hc : c = proposedOffset u v O i (O.1.2 z) (O.2 z))
    (hq : ∀ b ∈ Ioo s v, ¬ring O.1.1 (i+c) b)
    (hm : ancestor u r s O (i+c) = 0) :
    lineValue u A s (i+c) + (if c = 0 then 1 else 0) + (repeatsAt O D X z s v : ℝ) ≤
      lineValue u A v i := by
  obtain ⟨ha,he,_⟩ := h.keep i v ⟨hs.trans_lt hsv,hv⟩ hr
  rw [← hz] at he
  have ht : c ∈ readers (cell (O.1.2 z)) := by rw [hc]; exact best_legal _ _ _ _
  refine count_awards h.faster u ht (arrival D.1.1 i v) (matchSet O D X z s v)
    ?_ hsv ha he.symm (h.match_time hi hs hv hr hz hc hq hm)
  intro j _ k hk hjk
  have hk' := (Finset.mem_Ico.mp (Finset.mem_filter.mp
    (show k ∈ matchSet O D X z s v from hk)).1).2
  rw [hz] at hk'
  exact arrival_order h.discarded.1 hjk hk'

end TetrominoDeposition.Cell
