/-
Le Chen. T:sh-order, SQ1 unit Q1, part L5 on finite words: one more site of distance never
lowers the maximum of the two priced outputs. Book, Chapter 20. The proof follows the one-cell
modules of `Cell.priceGain`.
-/
module
public import TetrominoDeposition.Sh.MoveTravel
public import TetrominoDeposition.Cell.PriceGainClosure

@[expose] public section
noncomputable section
set_option autoImplicit false

open Function Set

namespace TetrominoDeposition.Sh

open Graphical Cell
open Cell.Competition (Pair Race Launch Letter Board Value keepOrdinary runPair Dominates Aligned
  start account evaluates)

namespace MoveSearch

variable {ρ : ℝ} {p : Race}

lemma align_box_step (d : ℤ) (L : ℕ) (g : Aligned p.original p.enlarged p.cut) (z : Launch) :
    let q := boxSend ρ d L p z
    Aligned q.original q.enlarged q.cut := by
  rcases z with ⟨_|i,e⟩
  · exact ⟨fun j hj => left_more (g.1 j hj) _ e,fun j hj => right_more (g.2 j hj) _ e⟩
  · exact aligned_send p g (some i,e)

lemma align_box (d : ℤ) (L : ℕ) (g : Aligned p.original p.enlarged p.cut) (w : List Launch) :
    let q := w.foldl (boxSend ρ d L) p
    Aligned q.original q.enlarged q.cut := by
  induction w generalizing p with
  | nil => exact g
  | cons z w ih => exact ih (align_box_step d L g z)

lemma original_word (ρ : ℝ) (d : ℤ) (L : ℕ) (p : Race) (w : List Launch) :
    (w.foldl (boxSend ρ d L) p).original = applyPair ρ p.original (keepOrdinary w) := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih =>
    rw [List.foldl_cons,ih]
    rcases z with ⟨_|i,e⟩ <;> rfl

lemma enlarged_word (ρ : ℝ) (d : ℤ) (L : ℕ) (p : Race) (w : List Launch) :
    (w.foldl (boxSend ρ d L) p).enlarged = applyPair ρ p.enlarged (moved ρ d L p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih =>
    rw [List.foldl_cons,ih]
    rcases z with ⟨_|i,e⟩ <;> rfl

lemma pair_projection (ρ : ℝ) (p : Pair) (w : List Letter) :
    applyPair ρ p w =
      ⟨w.foldl (fun Z z => spread ρ Z z.1 z.2) p.left,
       w.foldl (fun Z z => spread ρ Z z.1 z.2) p.right⟩ := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih => exact ih (act ρ p z.1 z.2)

lemma pair_entries (ρ : ℝ) (y : ℤ) (a : ℝ) (w : List Letter) :
    applyPair ρ (start y a) w = ⟨search ρ 0 0 w,search ρ y a w⟩ := by
  rw [pair_projection]
  rfl

/-- The price of the two outputs is the maximum over the common account. -/
lemma price_account (ρ : ℝ) (y : ℤ) (v b r a : ℝ) (w : List Letter) (ha : a = b-v*y+r) :
    IsGreatest (range (account v r (applyPair ρ (start y a) w))) (priced ρ y v b w : Value) := by
  let h := fun j : ℤ => v*(j:ℝ)
  have l := evaluate_search ρ w 0 0 h
  have s := Competition.eval_sub (evaluate_search ρ w y a h) r
  rw [zero_add] at l
  rw [show a + w.foldr (readRow ρ) h y - r = w.foldr (readRow ρ) h y - v*y + b by
    rw [ha]; ring] at s
  rw [pair_entries]
  exact Competition.eval_join l s

lemma dominates_box (ρ : ℝ) {y : ℤ} (hy : 1 ≤ y) (v b : ℝ) (d : ℤ) (L : ℕ) (w : List Launch) :
    Dominates (w.foldl (boxSend ρ d L) (runPair y v b)) := by
  apply Competition.dominates_of_aligned
  exact align_box (p := runPair y v b) d L (Competition.aligned_start y hy _) w

lemma gain_nonneg (ρ : ℝ) {y : ℤ} (hy : 1 ≤ y) (v b : ℝ) (d : ℤ) (L : ℕ) (w : List Launch) :
    0 ≤ gain ρ d L y v b w := by
  let p := runPair y v b
  let r := w.foldl (boxSend ρ d L) p
  have h : IsGreatest (range (account v 0 r.original))
      (priced ρ y v b (keepOrdinary w) : Value) := by
    dsimp only [r]
    rw [original_word]
    exact price_account ρ y v b 0 (b-v*y) _ (add_zero _).symm
  have h' : IsGreatest (range (account v v r.enlarged))
      (priced ρ (y+1) v b (moved ρ d L p w) : Value) := by
    dsimp only [r]
    rw [enlarged_word]
    exact price_account ρ (y+1) v b v (b-v*y) _ (by push_cast; ring)
  obtain ⟨j,hj⟩ := h.1
  apply sub_nonneg.mpr
  apply WithBot.coe_le_coe.mp
  exact hj.ge.trans ((Competition.account_dom (dominates_box ρ hy v b d L w) v j).trans
    (h'.2 ⟨_,rfl⟩))

/-! ### Fewer letters give lower values -/

lemma row_le (ρ : ℝ) (z : Letter) (h : Profile ℝ) : h ≤ readRow ρ z h := by
  intro i
  rcases z with ⟨j,e⟩
  by_cases hi : i = j
  · subst i
    exact (le_add_of_nonneg_right zero_le_one).trans (row_stay ρ h j e)
  · exact (row_other ρ h e hi).ge

lemma row_mono (ρ : ℝ) (z : Letter) : Monotone (readRow ρ z) := by
  intro h f g i
  unfold readRow
  split
  · split
    · exact max_le_max (add_le_add (g _) le_rfl)
        (max_le_max (add_le_add (g _) le_rfl) (add_le_add (g _) le_rfl))
    · exact add_le_add (g _) le_rfl
  · exact g i

lemma subword_row (ρ : ℝ) {w W : List Letter} (g : w.Sublist W) (h : Profile ℝ) :
    w.foldr (readRow ρ) h ≤ W.foldr (readRow ρ) h := by
  induction g with
  | slnil => exact le_rfl
  | cons z _ ih => exact ih.trans (row_le ρ z _)
  | cons_cons z _ ih => exact row_mono ρ z ih

lemma price_nonneg (ρ : ℝ) (w : List Letter) (y : ℤ) (v b : ℝ) : 0 ≤ priced ρ y v b w := by
  apply le_max_of_le_left
  have h := subword_row ρ (List.nil_sublist w) (fun j => v*(j:ℝ)) 0
  simpa only [List.foldr_nil,Int.cast_zero,mul_zero] using h

end MoveSearch

open MoveSearch

theorem moveGain : MoveGain := fun ρ _ hy v b d L _ w =>
  ⟨original_word ρ d L _ w,enlarged_word ρ d L _ w,dominates_box ρ hy v b d L w,
    gain_nonneg ρ hy v b d L w⟩

end TetrominoDeposition.Sh
