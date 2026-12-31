/-
Le Chen. The positive-time tail uses the first copy in increasing order. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.LineInput.Branch
public import TetrominoDeposition.Shells.PassageAgreement.Window

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.LineInput

open Graphical

variable {n m : Counts} {k l : Cell.Bits} {X : Cell.AxisZ} {o : ZeroOption} {i : ℤ}
  {a b : Layer} {d : Decision}
variable {s : Time}

abbrev moves := ({-1,0,1} : Finset ℤ)

lemma past_cut {x t : ℝ} (h : after x ≤ before t) : x < t :=
  PassageAgreement.after_le_before.mp h

/-- Once past zero, each next decision is at a strictly later physical time
on the first sample. -/
lemma advance (hn : regular n) (ha : after (s : ℝ) ≤ a)
    (hd : d ∈ candidates (pair n m k l) o a b i) :
    ∃ r ∈ Ioc s (time b).toNNReal, ring n i r ∧ d.post = after (r : ℝ) := by
  obtain ⟨_,hb,x,hx,hr⟩ := hd
  have hs : (0 : ℝ) ≤ s := s.2
  rcases hr with ⟨t,e,hl,rfl,ht,_⟩ | ⟨_,_,rfl,_,_⟩ | ⟨_,_,rfl,_,_⟩
  · have hst := past_cut (ha.trans hx)
    have hpos := hs.trans_lt hst
    have htb : t ≤ time b := Prod.Lex.monotone_fst _ _ (ht.symm.trans_le hb)
    refine ⟨t.toNNReal,⟨?_,Real.toNNReal_mono htb⟩,positive hn hpos hl,?_⟩
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t hpos.le]
      exact hst
    · rwa [Real.coe_toNNReal t hpos.le]
  · exact (hs.not_gt (past_cut (ha.trans hx))).elim
  · have h : between < after (s : ℝ) := by
      rcases hs.eq_or_lt with h | h
      · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨h,show (1:Fin 3) < 2 by decide⟩)
      · exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)
    exact (h.not_ge (ha.trans hx)).elim

end TetrominoDeposition.Shells.LineInput
