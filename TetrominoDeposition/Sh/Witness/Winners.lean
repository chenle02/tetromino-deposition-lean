/-
Le Chen. T:sh-order, I12c. Values at winning sites and the rightmost tie rule. Book,
Chapter 20. Adapted from Exchange/WitnessInsert.lean, value_le, win_value and rightmost.
-/
module

public import TetrominoDeposition.Sh.Witness.Scores

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Witness

open Graphical Shells
open Anchor (pre)
open Bar (edgeMarks pval hMax)
open Ages.Insert (addRing)

universe u

variable {n : Counts} {r H s t : Time} {l : Ordered.Offers} {x y z i : ℤ}
  {d : Datum} {a b j K R L : ℝ}

lemma choice (l : Ordered.Offers) (f : Fin l.size → WithBot ℝ) :
    ∃ k, Finset.univ.sup f = f k := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨(⟨0,l.nonempty⟩ : Fin l.size),Finset.mem_univ _⟩ f
  exact ⟨k,hk⟩

lemma raw_le (hn : good n) (hr : r ≤ H) (l : Ordered.Offers) (x : ℤ) :
    Bar.dA n edgeMarks r H l x + hMax n edgeMarks r x ≤ Bar.mABot n edgeMarks H l := by
  obtain ⟨k,hk⟩ := choice l (fun k => (↑(l.offer k):WithBot ℝ) + pval n edgeMarks r H x (l.site k))
  rw [Bar.dA,hk,add_assoc,add_comm (pval _ _ _ _ _ _)]
  exact (add_le_add le_rfl (Bar.Winner.through hn hr x (l.site k))).trans
    (Finset.le_sup (f := fun k => (↑(l.offer k):WithBot ℝ) + Bar.sMax n edgeMarks H (l.site k))
      (Finset.mem_univ k))

lemma win_iff (hn : good n) (hr : r ≤ H) :
    x ∈ Bar.winSitesA n edgeMarks H l r ↔
      Bar.dA n edgeMarks r H l x + hMax n edgeMarks r x = Bar.mABot n edgeMarks H l := by
  constructor
  · rintro ⟨k,y,he⟩
    refine le_antisymm (raw_le hn hr l x) ?_
    rw [← he,add_right_comm]
    exact add_le_add (Finset.le_sup (f := fun k => (↑(l.offer k):WithBot ℝ) +
      pval n edgeMarks r H x (l.site k)) (Finset.mem_univ k))
      ((Bar.hMax_isGreatest hn r x).2 ⟨y,rfl⟩)
  intro he
  obtain ⟨k,hk⟩ := choice l (fun k => (↑(l.offer k):WithBot ℝ) + pval n edgeMarks r H x (l.site k))
  obtain ⟨y,hy⟩ := (Bar.hMax_isGreatest (m := edgeMarks) hn r x).1
  refine ⟨k,y,?_⟩
  rw [← he,Bar.dA,hk,← hy,add_right_comm]

lemma val_le (hn : good n) (hr : r ≤ H) (l : Ordered.Offers) (x : ℤ) :
    arr n r H l x + ↑(cont n r x) ≤ high n H l := by
  rw [← arr_raw,cont_coe hn,← high_raw,← qadd,qle]
  exact raw_le hn hr _ _

lemma win (hn : good n) (hr : r ≤ H) :
    x ∈ Bar.winSitesA n edgeMarks H (uprightOffers l) r ↔
      arr n r H l x + ↑(cont n r x) = high n H l := by
  rw [← arr_raw,cont_coe hn,← high_raw,← qadd,qeq,win_iff hn hr]

lemma top_at (hn : good n) (hr : r ≤ H) (l : Ordered.Offers) :
    ∃ (x : ℤ) (v : ℝ), arr n r H l x = (v : WithBot ℝ) ∧ (high n H l).unbotD (0:ℝ) = v + cont n r x := by
  obtain ⟨x,hx⟩ := (Bar.winnersFinite n edgeMarks hn r H hr (uprightOffers l)).2.1
  have he := (win hn hr).mp hx
  rw [← high_coe hn] at he
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (show arr n r H l x ≠ ⊥ from fun e =>
    WithBot.coe_ne_bot (he.symm.trans (by rw [e,WithBot.bot_add])))
  rw [← hv,← WithBot.coe_add] at he
  exact ⟨x,v,hv.symm,WithBot.coe_inj.mp he.symm⟩

lemma rightmost (hn : good n) (hr : r ≤ H)
    (hz : Bar.posA n edgeMarks H (uprightOffers l) r = z) :
    arr n r H l z + ↑(cont n r z) = high n H l ∧
    arr n r H l (z+1) + ↑(cont n r (z+1)) < high n H l := by
  obtain ⟨hf,hm,_⟩ := Bar.winnersFinite n edgeMarks hn r H hr (uprightOffers l)
  have hx : z ∈ Bar.winSitesA n edgeMarks H (uprightOffers l) r :=
    hz ▸ Int.csSup_mem hm hf.bddAbove
  refine ⟨(win hn hr).mp hx,(val_le hn hr l _).lt_of_ne fun e => ?_⟩
  have : z+1 ≤ Bar.posA n edgeMarks H (uprightOffers l) r :=
    le_csSup hf.bddAbove ((win hn hr).mpr e)
  omega

lemma single_pos (n : Counts) (r H : Time) (l : Ordered.Offers) :
    Bar.posA n edgeMarks H (uprightOffers (Exchange.single l)) r =
      Bar.posJ n edgeMarks H (uprightOffers l) r := by
  have h : uprightOffers (Exchange.single l) = Exchange.single (uprightOffers l) := by
    simp [uprightOffers,Exchange.single]
  rw [h]
  unfold Bar.posA Bar.posJ Bar.winSitesA Bar.winSitesJ
  have hm : Bar.mABot n edgeMarks H (Exchange.single (uprightOffers l)) =
      Bar.mJBot n edgeMarks H (uprightOffers l) := by
    have : Unique (Fin (Exchange.single (uprightOffers l)).size) :=
      inferInstanceAs (Unique (Fin 1))
    rw [Bar.mABot,Finset.univ_unique,Finset.sup_singleton]
    exact zero_add _
  rw [hm]
  congr 1
  ext w
  simp [Exchange.single]

end TetrominoDeposition.Sh.Upright.Witness
