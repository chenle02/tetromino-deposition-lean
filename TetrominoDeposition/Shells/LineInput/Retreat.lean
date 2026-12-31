/-
Le Chen. Negative-time actions enter the decreasing search on the second copy. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.LineInput.Zero

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.LineInput

open Graphical

variable {n m : Counts} {k l : Cell.Bits} {X : Cell.AxisZ} {o : ZeroOption} {i : ℤ}
  {a b : Layer} {d : Decision}

/-- Which negative-half physical times are still possible. -/
def covers (a : Layer) (w : Set Time) : Prop :=
  ∀ r : Time, 0 < r → a ≤ before (-(r : ℝ)) → r ∈ w

lemma initial_cover (a : Layer) : covers a (Ioc 0 (-time a).toNNReal) := by
  intro r hr ha
  have hx : time a ≤ -(r : ℝ) := Prod.Lex.monotone_fst _ _ ha
  have he : (r : ℝ) ≤ -time a := le_neg.mpr hx
  exact ⟨hr,by simpa only [Real.toNNReal_coe] using Real.toNNReal_mono he⟩

lemma next_cover (t : Time) : covers (after (-(t : ℝ))) (Ioo 0 t) := by
  intro r hr ha
  exact ⟨hr,NNReal.coe_lt_coe.mp (neg_lt_neg_iff.mp (past_cut ha))⟩

lemma retreat {w : Set Time} (hm : regular m) (hw : covers a w)
    (hd : d ∈ candidates (pair n m k l) o a b i) (hlt : d.post < before 0) :
    ∃ r ∈ w, ring m i r ∧ covers d.post (Ioo 0 r) := by
  obtain ⟨_,_,x,hx,hr⟩ := hd
  rcases hr with ⟨t,e,hl,rfl,ht,_⟩ | ⟨_,_,_,ht,_⟩ | ⟨_,_,_,ht,_⟩
  · have ht0 := past_cut (ht.symm.trans_le hlt.le)
    have hf := negative hm ht0 hl
    have eq : -(((-t).toNNReal : Time) : ℝ) = t := by
      rw [Real.coe_toNNReal _ (neg_nonneg.mpr ht0.le),neg_neg]
    refine ⟨(-t).toNNReal,hw _ hf.1 (by rwa [eq]),hf,?_⟩
    rw [ht]
    simpa only [eq] using next_cover (-t).toNNReal
  · exact (hlt.not_ge (ht.symm ▸ show before 0 ≤ between from
      Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,by decide⟩))).elim
  · exact (hlt.not_ge ((CuttingPlanarity.pre_lt_post _).le.trans_eq ht.symm)).elim

end TetrominoDeposition.Shells.LineInput
