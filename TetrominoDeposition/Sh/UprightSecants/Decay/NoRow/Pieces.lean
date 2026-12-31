/-
Le Chen. I4b, following SQ1 Q5d(c). An optimal anchor word and all its optimal prefixes.
Adapted from this project’s Ages modules, GapPiecesRange, GapPieces, GapPiecesCut,
GapPiecesTrace. Adapted from Sh/Decay/NoRow/Pieces.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Confined
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

open Ages.Diagram (confined)
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {a t W q : ℝ} {x y : ℤ}

lemma score_instant (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (y : ℤ) :
    X.score 0 0 0 y ω = 0 := by
  obtain ⟨i,k,hk,he⟩ := score_winner hn hd 0 0 0 y
  simp only [slabWeight,slab_zero,initialWindow,physical,Real.toNNReal_zero,best_instant hn] at hk
  split at hk
  · rw [← WithBot.coe_zero,WithBot.coe_inj] at hk
    rw [he,zero_mul,add_zero,hk]
  · simp at hk

lemma trace_take (cs : List ℤ) (y : ℤ) (j : ℕ) :
    tracedSites cs y j = y + (cs.take j).sum := by
  induction cs generalizing y j with
  | nil => simp [tracedSites]
  | cons c cs ih =>
    cases j with
    | zero => simp [tracedSites]
    | succ j => simp [tracedSites,ih,add_assoc]

def GapInside (X : Diagram Ω) (ω : Ω) (t W : ℝ) (y : ℤ) :=
  ∀ cs i, moves (3/4) (X.N ω) full 0 y (Ioc 0 (X.physical t)) cs i (X.score 0 t 0 y ω) →
    confined W cs y

lemma gap_inside (he : ω ∉ X.leaves t W) : X.GapInside ω t W 0 := by
  intro cs i hm j
  rw [trace_take,zero_add]
  rw [score_zero] at hm
  apply le_of_not_gt
  intro hi
  refine he ⟨cs,i,hm,min j cs.length,min_le_right _ _,?_⟩
  rcases le_total j cs.length with hj|hj
  · rwa [min_eq_left hj]
  · rwa [min_eq_right hj,List.take_length,← List.take_of_length_le hj]

lemma GapInside.last (h : X.GapInside ω (a+t) W y)
    (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hy : |(y:ℝ)| ≤ W) (hq : X.HasScore a t 0 x y ω q)
    (he : X.score 0 a 0 x ω + q = X.score 0 (a+t) 0 y ω) :
    |(x:ℝ)| ≤ W ∧ X.GapInside ω a W x ∧
      ω ∈ X.boxReward a t W q true ∪ X.boxReward a t W q false := by
  obtain ⟨r,hr,hqr⟩ := hq
  rw [zero_mul,add_zero] at hqr
  subst q
  obtain ⟨us,hu⟩ := ((best_coe hn (X.slab a t).property).mp hr).1
  have hx := ((wordLaw (3/4) (by constructor <;> norm_num)).2 _ _ _ _ _ _ _ _ hu).1
  have split (vs : List ℤ) (i : ℤ) (hv : moves (3/4) (X.N ω) full 0 x (Ioc 0 (X.physical a))
      vs i (X.score 0 a 0 x ω)) : confined W (us ++ vs) y := by
    apply h _ i
    have hm : X.physical a ≤ X.physical (a+t) := X.physical_mono (le_add_of_nonneg_right ht)
    refine ((cutLaw (3/4) (by constructor <;> norm_num) _ hn full 0 _ _ bot_le hm i y).1 _ _).mpr
      ⟨x,us,vs,_,_,?_,hv,rfl,he.symm⟩
    rw [← X.slab_finish ha ht,← X.slab_start a t]
    exact hu
  obtain ⟨i,k,hk,he'⟩ := score_winner hn hd 0 a 0 x
  rw [zero_mul,add_zero] at he'
  simp only [slabWeight,slab_zero,initialWindow] at hk
  obtain ⟨vs,hv⟩ := ((best_coe hn bot_le).mp hk).1
  rw [← he'] at hv
  have H := split vs i hv
  have hs : |(x:ℝ)| ≤ W := by
    have H' := H us.length
    rwa [trace_take,List.take_append_of_le_length (le_refl _),List.take_length,← hx] at H'
  refine ⟨hs,?_,?_⟩
  · intro ws j hj m
    have h' := split ws j hj (us.length+m)
    rw [trace_take,List.take_length_add_append,List.sum_append,← add_assoc,← hx] at h'
    rwa [trace_take]
  · have hc : confined W us y := by
      intro j
      rw [trace_take]
      rcases le_total j us.length with hj|hj
      · have h' := H j
        rwa [trace_take,List.take_append_of_le_length hj] at h'
      · rwa [List.take_of_length_le hj,← hx]
    obtain ⟨⟨k,hk⟩,hr'⟩ := hu
    have hh : r ≤ reward (3/4) us := hr'.le
    rcases le_total y x with hxy|hxy
    · exact .inl ⟨x,y,hs,hy,hxy,us,k,hk,hc,hh⟩
    · exact .inr ⟨x,y,hs,hy,hxy,us,k,hk,hc,hh⟩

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
    obtain ⟨hi,hj,hk⟩ := h.last hn hd ha ht hy hb hb'
    obtain ⟨x,q,hx,hx',hq,hq'⟩ := ih hi hj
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
        exact ⟨hb,hk⟩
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

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
