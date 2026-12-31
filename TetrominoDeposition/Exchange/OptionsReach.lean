/-
Le Chen. A path from a listed site stays within the reach statistic at every time inside
the horizon, and every site has a continuation. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsMiddle
public import TetrominoDeposition.Exchange.WinnersMeet

@[expose] public section
noncomputable section

open Set Filter Topology

namespace TetrominoDeposition.Exchange

open Shells PriceSample
open Graphical (Counts good Time)

variable {n : Counts} {b : Cell.Bits} {s t hor r : Time} {i x : ℤ} {p : History}
  {l : Ordered.Offers} {X : Cell.AxisZ} {o : ZeroOption}

lemma site_near (hp : p.Valid X o) (c : Layer) : |p.site c - p.start| ≤ p.word.length := by
  refine traced_near _ _ _ fun m hm => ?_
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
  exact move_near (hp.2.2.2.2.1 d hd).1

/-- Every site has a continuation. -/
lemma continues (hn : good n) (b : Cell.Bits) (hst : s ≤ t) (i : ℤ) :
    ∃ p : History, p.Across (pastAxis n b) none (before (-(t:ℝ))) (before (-(s:ℝ))) ∧ p.start = i := by
  obtain ⟨w,hw,-⟩ := ((Graphical.path_formula hn (Cell.marks b) s t hst i).2.1 0).1
  rw [← (passageAgreement n hn b 0 s t hst i).1] at hw
  obtain ⟨p,h1,h2,-⟩ := hw
  exact ⟨p,h1,h2⟩

/-- The whole paths from one site visit a bounded set. -/
lemma sites_bounded (hn : good n) (b : Cell.Bits) (hor : Time) (i : ℤ) :
    ∃ M : ℤ, ∀ p, Whole n b hor p → p.start = i → ∀ c, |p.site c| ≤ M := by
  obtain ⟨M,hM⟩ := ((Graphical.path_formula hn (Cell.marks b) 0 hor bot_le i).1.image
    fun w => w.1.length).bddAbove
  refine ⟨|i|+M,fun p hp hs c => ?_⟩
  have h1 : (p.word,p.finish,p.reward) ∈ Graphical.routes n (Cell.marks b) 0 hor i := by
    rw [← (passageAgreement n hn b 0 0 hor bot_le i).1]
    exact ⟨p,whole_iff.mp hp,hs,rfl⟩
  have h2 : p.word.length ≤ M := hM ⟨_,h1,rfl⟩
  have h3 := site_near hp.1 c
  rw [hs] at h3
  have h4 := abs_sub_abs_le_abs_sub (p.site c) i
  have h5 : (p.word.length:ℤ) ≤ M := by exact_mod_cast h2
  linarith

/-- A site of a whole path from the list or from the singleton is in reach. -/
lemma site_reach (hn : good n) (hp : Whole n b hor p)
    (hs : p.start = l.j ∨ ∃ k, l.site k = p.start) (hr : r < hor) :
    |(p.site (before (-(r:ℝ))):ℝ)| ≤ reachVal n b hor hor l := by
  have hr' : (r:ℝ) < hor := hr
  -- the values are bounded
  have hB : BddAbove {v : ℝ | ∃ (q : ℚ) (x st : ℤ), 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ hor ∧
      (st = l.j ∨ ∃ k : Fin l.size, l.site k = st) ∧
      Cell.passage n (Cell.marks b) (Real.toNNReal (hor - (q : ℝ))) hor x st ≠ ⊥ ∧
        v = |(x : ℝ)|} := by
    choose M hM using fun i => sites_bounded hn b hor i
    have hfin : ({l.j} ∪ range l.site).Finite := (finite_singleton _).union (finite_range _)
    obtain ⟨K,hK⟩ := (hfin.image M).bddAbove
    refine ⟨K,?_⟩
    rintro v ⟨q,x,st,h0,h1,hst,hx,rfl⟩
    set u : Time := Real.toNNReal (hor - (q:ℝ)) with hu
    have huh : u ≤ hor := by
      rw [hu,Real.toNNReal_le_iff_le_coe]
      linarith
    have hv : pval n b u hor x st ≠ ⊥ := by
      obtain ⟨w,hw⟩ := WithBot.ne_bot_iff_exists.mp hx
      rw [pval,← hw]
      exact WithBot.coe_ne_bot
    obtain ⟨p1,h2,-⟩ := pval_attained hn huh hv
    obtain ⟨p2,h3,h4⟩ := continues hn b (bot_le : (0:Time) ≤ u) x
    obtain ⟨h5,-,h6⟩ := join_at h2 ⟨h3,h4,rfl⟩
    have h7 := hM st _ (whole_iff.mpr h5.1) h5.2.1 (before (-(u:ℝ)))
    rw [h6] at h7
    have h8 : M st ≤ K := hK (mem_image_of_mem M (by
      rcases hst with h | ⟨k,h⟩
      · exact .inl h
      · exact .inr ⟨k,h⟩))
    exact_mod_cast h7.trans h8
  -- a rational time just before
  obtain ⟨a,ha,hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (sub_one_lt _)).mp
    (site_left hp.1 (-(r:ℝ)))
  have ha' : a < -(r:ℝ) := ha
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn (show max (a+hor) 0 < -(r:ℝ)+hor from
    max_lt (by linarith) (by linarith))
  have h3 : a + hor < q := (le_max_left _ _).trans_lt h1
  have h4 : (0:ℝ) < q := (le_max_right _ _).trans_lt h1
  have hr0 : (0:ℝ) ≤ r := r.coe_nonneg
  set u : Time := Real.toNNReal (hor - (q:ℝ)) with hu
  have hu' : (u:ℝ) = hor - q := Real.coe_toNNReal _ (by linarith)
  have huh : u ≤ hor := by
    rw [← NNReal.coe_le_coe,hu']; linarith
  have hsite : p.site (before (-(u:ℝ))) = p.site (before (-(r:ℝ))) := by
    refine hsub ⟨?_,?_⟩ <;> rw [hu'] <;> linarith
  obtain ⟨h5,-,-⟩ := split_at (whole_iff.mp hp) (.inl rfl : IsLayer none (before (-(u:ℝ))))
    (before_le (by rw [neg_le_neg_iff]; exact huh))
    (before_le (by rw [neg_le_neg_iff]; exact u.coe_nonneg))
  have h6 := reward_le_pval hn huh h5
  refine le_csSup hB ⟨q,p.site (before (-(r:ℝ))),p.start,h4.le,by linarith,
    hs,?_,rfl⟩
  intro h
  rw [hsite,pval,h] at h6
  exact absurd (le_bot_iff.mp h6) WithBot.coe_ne_bot

end TetrominoDeposition.Exchange
