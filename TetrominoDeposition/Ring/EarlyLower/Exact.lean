/-
Le Chen. Rational cuts can separate all actual launches. Book L:rc-early, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.Subword
public import TetrominoDeposition.Ring.Confined.Windows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Early

open Graphical Lift Shortfall Returns Confined

variable {L : ℕ} [NeZero L] {n : Counts} {s t : Time}

/-- A rational separator may be chosen after the previous cut and the
start of the window. Its total count is precisely the last prior rank. -/
lemma orders_full (L : ℕ) [NeZero L] (hn : regular n) (m : Cell.Bits) (s t : Time) :
    orders (Cell.fieldOf n m) s (sliceWord L n m s t).reverse t := by
  generalize hj : total (sites L n) t = j
  induction j using Nat.strong_induction_on generalizing t with
  | _ j ih =>
    rcases le_or_gt (total (sites L n) t) (total (sites L n) s) with h|h
    · have he : (word L n m t).length ≤ total (sites L n) s := by simpa [word] using h
      simp only [sliceWord,List.drop_eq_nil_of_le he,List.reverse_nil,orders]
    obtain ⟨u,p,cut,i,hi⟩ := last_cut hn (lt_of_le_of_lt (Nat.zero_le _) h)
    obtain ⟨r,hlo,hu⟩ := between (max_lt (after_start cut hn hi h) cut.lt)
    obtain ⟨hs,hp⟩ := max_lt_iff.mp hlo
    have he : total (sites L n) (stamp r) = total (sites L n) p :=
      le_antisymm ((total_le_prior hn hu).trans_eq (cut.prior_eq hn))
        (total_mono L hn hp.le)
    have hsmall : total (sites L n) p < j := by
      rw [← hj,cut.total_eq hn hi]
      exact Nat.lt_succ_self _
    have hr := ih _ hsmall (stamp r) he
    have hw : sliceWord L n m s (stamp r) = sliceWord L n m s p := by
      simp only [sliceWord,word,he]
    rw [hw] at hr
    let e := m (i.val,leftLim (n i.val) u)
    rw [sliceWord,drop_last cut hn hi h,List.reverse_append,List.reverse_singleton,
      List.singleton_append,orders]
    refine ⟨e,r,rfl,hs.le,hu.trans_le cut.le,?_,hr⟩
    have hreg := ((Cell.decomposition n hn m).2 e).1
    have hf := (Cell.stream_ring hn m e).mpr ⟨hi,rfl⟩
    exact ((hreg i.val).2.1.le_leftLim hu).trans_lt (hf.2.trans_le ((hreg i.val).2.1 cut.le))

lemma above_iff (hL : 3 ≤ L) (hn : regular n) (m : Cell.Bits) (s t : Time)
    (x : ZMod L) (h : ℝ) :
    Cell.fieldOf n m ∈ above s t x h ↔ h < run (sliceWord L n m s t) 0 x := by
  constructor
  · rintro ⟨w,hw,ho⟩
    exact hw.trans_le (sublist_le (window_fits hL n m s t) (orders_sublist hn ho) 0 x)
  · intro hw
    exact ⟨_,by rwa [List.reverse_reverse],orders_full L hn m s t⟩

end TetrominoDeposition.Ring.Early
