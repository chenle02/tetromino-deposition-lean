/-
Le Chen. Split a confined flat winner into equal-duration pieces. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapPiecesRange
public import TetrominoDeposition.Ages.GuardPenaltyStep

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω} {t W : ℝ}

private def gapCons {α : Type*} (a : α) (f : ℕ → α) : ℕ → α
  | 0 => a
  | j+1 => f j

lemma GapInside.pieces (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (ht : 0 ≤ t)
    (n : ℕ) {y : ℤ} (hy : |(y:ℝ)| ≤ W) (h : X.GapInside ω (n*t) W y) :
    ∃ x : ℕ → ℤ, ∃ q : ℕ → ℝ, x 0 = y ∧ (∀ j ≤ n, |(x j:ℝ)| ≤ W) ∧
      (∑ j ∈ Finset.range n, q j) = X.score 0 (n*t) 0 y ω ∧
      ∀ j < n, let a := ((n-1-j:ℕ):ℝ)*t
        X.HasScore a t 0 (x (j+1)) (x j) ω (q j) ∧
        ω ∈ X.boxReward a t W (q j) true ∪ X.boxReward a t W (q j) false := by
  induction n generalizing y with
  | zero =>
    exact ⟨fun _ => y,fun _ => 0,rfl,fun _ _ => hy,by simp [score_instant hn hd],
      fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ht
    have he : ((n+1:ℕ):ℝ)*t = n*t+t := by rw [Nat.cast_succ,add_mul,one_mul]
    rw [he] at h
    obtain ⟨i,b,hb,hb'⟩ := score_cut hn hd le_rfl ha ht 0 y
    rw [zero_add] at hb
    obtain ⟨x,q,hx,hx',hq,hq'⟩ := ih (h.start ha ht hb hb') (h.inherit hn hd ht hb hb')
    refine ⟨gapCons y x,gapCons b q,rfl,?_,?_,?_⟩
    · intro j hj
      cases j with
      | zero => exact hy
      | succ j => exact hx' j (Nat.le_of_succ_le_succ hj)
    · rw [Finset.sum_range_succ',he]
      exact (congrArg (· + b) hq).trans hb'
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_sub_cancel,Nat.sub_zero,gapCons,hx]
        exact ⟨hb,h.box hn hd ha ht hy hb hb'⟩
      | succ j =>
        have heq : n+1-1-(j+1) = n-1-j := by omega
        simp only [heq,gapCons]
        exact hq' j (Nat.lt_of_succ_lt_succ hj)

/-- The first listed piece is the last one in physical time. -/
lemma gap_pieces (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (ht : 0 ≤ t)
    (n : ℕ) (hW : 0 ≤ W) (he : ω ∉ X.leaves (n*t) W) :
    ∃ x : ℕ → ℤ, ∃ q : ℕ → ℝ, x 0 = 0 ∧ (∀ j ≤ n, |(x j:ℝ)| ≤ W) ∧
      (∑ j ∈ Finset.range n, q j) = X.score 0 (n*t) 0 0 ω ∧
      ∀ j < n, X.HasScore (((n-1-j:ℕ):ℝ)*t) t 0 (x (j+1)) (x j) ω (q j) ∧
        ω ∈ X.boxReward (((n-1-j:ℕ):ℝ)*t) t W (q j) true ∪
          X.boxReward (((n-1-j:ℕ):ℝ)*t) t W (q j) false :=
  (gap_inside he).pieces hn hd ht n (by simpa using hW)

end TetrominoDeposition.Ages.Diagram
