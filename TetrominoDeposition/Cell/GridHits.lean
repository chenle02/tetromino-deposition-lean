/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.ForwardGrid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {x y z q : ℤ} {J C : Finset ℤ} {s t u r : Time} {m k : ℕ}
variable {Ω : Type*} {N : Ω → Counts} {ω : Ω} {M : ℕ}

lemma ahead_widen {s' t' : Time} (h : ahead n t J C k x s)
    (hs : s' ≤ s) (ht : t ≤ t') : ahead n t' J C k x s' := by
  induction k generalizing x s s' with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,c,hc,hf,j,hj,h'⟩ := h
    exact ⟨u,⟨hs.trans_lt hu.1,hu.2.trans ht⟩,c,hc,hf,j,hj,ih h' le_rfl⟩

lemma ahead_margin (h : ahead n t J C k x u) :
    ∃ v, u < v ∧ ahead n t J C k x v := by
  cases k with
  | zero =>
    obtain ⟨v,hv⟩ := exists_gt u
    exact ⟨v,hv,trivial⟩
  | succ k =>
    obtain ⟨v,hv,h'⟩ := h
    obtain ⟨w,hu,hw⟩ := exists_between hv.1
    exact ⟨w,hu,v,⟨hw,hv.2⟩,h'⟩

lemma ahead_of_grid (hn : regular (N ω)) (hm : m ≤ M)
    (h : ω ∈ forwardGrid N s r J C M k x m) :
    ahead (N ω) (tick s r M) J C k x (tick s r (M-m)) := by
  induction k generalizing x m with
  | zero => trivial
  | succ k ih =>
    simp only [forwardGrid,mem_iUnion,mem_inter_iff,Finset.mem_range] at h
    obtain ⟨i,hi,c,hc,j,hj,hit,rest⟩ := h
    obtain ⟨v,hv,hf⟩ := (occupied_iff hn).mp hit
    have eq : M-(i+1)+1 = M-i := by omega
    rw [eq] at hv
    exact ⟨v,⟨(tick_mono s r (show M-m ≤ M-(i+1) by omega)).trans_lt hv.1,
      hv.2.trans (tick_mono s r (Nat.sub_le M i))⟩,c,hc,hf,j,hj,
      ahead_widen (ih (hi.le.trans hm) rest) hv.2 le_rfl⟩

end TetrominoDeposition.Cell
