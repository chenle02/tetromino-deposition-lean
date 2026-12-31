/-
Le Chen. The base total of the upright bar at the two ends of the horizon.
Proofs of `BaseAtZero` and `BaseAtHor` (Bar/BaseTarget.lean), for every contact.
At the cut zero the continuation is zero and a shift does not change the largest entry. At the
cut `hor` the arrivals sit at the sites of the list and of the singleton, so the shift moves
the list and nothing else.
-/
module

public import TetrominoDeposition.Bar.BaseTarget
public import TetrominoDeposition.Bar.PriceBound

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceIdentity (wb_max_add wbSup_add univ_fin_size_nonempty shiftArr_sSup_eq
  passage_self_eq range_finite_of_support_finite)
open Exchange.PriceSample (shiftArr)

variable {n : Counts} {m : Marks} {hor : Time} {l : Ordered.Offers} {bp : ℝ}

/-- An empty window holds the path that stays, with reward zero, and no other. -/
lemma pval_self (s : Time) (x y : ℤ) :
    pval n m s s x y = if x = y then (0 : WithBot ℝ) else ⊥ := by
  unfold pval
  rw [passage_self_eq]
  split_ifs with h
  · exact congrArg (fun q : ℝ => (q : WithBot ℝ)) Int.cast_zero
  · rfl

lemma hMax_start (y : ℤ) : hMax n m 0 y = 0 := by
  have h : IsGreatest (range fun x => pval n m 0 0 x y) 0 := by
    constructor
    · exact ⟨y, by dsimp only; rw [pval_self, ite_eq_left rfl]⟩
    · rintro _ ⟨x, rfl⟩
      dsimp only
      rw [pval_self]
      split_ifs <;> simp
  exact h.csSup_eq

/-- The free score is attained at some start. -/
lemma sMax_greatest (hn : good n) (i : ℤ) :
    IsGreatest (range fun y => pval n m 0 hor y i) (sMax n m hor i) := by
  have hf := range_finite_of_support_finite (finite_pval (m := m) hn 0 hor i)
  exact ⟨(range_nonempty _).csSup_mem hf, fun _ hz => le_csSup hf.bddAbove hz⟩

lemma dA_term_le (k : Fin l.size) (r : Time) (y : ℤ) :
    ((l.offer k : ℝ) : WithBot ℝ) + pval n m r hor y (l.site k) ≤ dA n m r hor l y :=
  Finset.le_sup (f := fun k : Fin l.size =>
    ((l.offer k : ℝ) : WithBot ℝ) + pval n m r hor y (l.site k)) (Finset.mem_univ k)

/-- With the whole horizon ahead the best score is the better of the two best totals. -/
lemma sSup_fArr_zero (hn : good n) :
    sSup (range (fArr n m 0 hor l bp)) =
      max (mABot n m hor l) (mJBot n m hor l + (bp : WithBot ℝ)) := by
  have hb : BddAbove (range (fArr n m 0 hor l bp)) :=
    (range_finite_of_support_finite (finite_fArr hn)).bddAbove
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨y, rfl⟩
    refine max_le_max ?_ (add_le_add ((sMax_greatest hn l.j).2 ⟨y, rfl⟩) le_rfl)
    exact Finset.sup_mono_fun fun k _ =>
      add_le_add le_rfl ((sMax_greatest hn (l.site k)).2 ⟨y, rfl⟩)
  · refine max_le (Finset.sup_le fun k _ => ?_) ?_
    · obtain ⟨y, hy⟩ := (sMax_greatest (m := m) (hor := hor) hn (l.site k)).1
      rw [← hy]
      exact ((dA_term_le k 0 y).trans (le_max_left _ _)).trans (le_csSup hb ⟨y, rfl⟩)
    · obtain ⟨y, hy⟩ := (sMax_greatest (m := m) (hor := hor) hn l.j).1
      unfold mJBot
      rw [← hy]
      exact (le_max_right (dA n m 0 hor l y) _).trans (le_csSup hb ⟨y, rfl⟩)

theorem baseAtZero : BaseAtZero := by
  intro n m hn hor l bp
  have hb : BddAbove (range (fArr n m 0 hor l bp)) :=
    (range_finite_of_support_finite (finite_fArr hn)).bddAbove
  unfold baseBot baseArr
  simp only [hMax_start, add_zero]
  rw [shiftArr_sSup_eq hb, sSup_fArr_zero hn]

/-! ### The cut at the horizon -/

lemma dA_self_le {y : ℤ} {c : WithBot ℝ}
    (h : ∀ k : Fin l.size, l.site k = y → ((l.offer k : ℝ) : WithBot ℝ) ≤ c) :
    dA n m hor hor l y ≤ c := by
  refine Finset.sup_le fun k _ => ?_
  rw [pval_self]
  by_cases hk : y = l.site k
  · rw [ite_eq_left hk, add_zero]; exact h k hk.symm
  · rw [ite_eq_right hk, WithBot.add_bot]; exact bot_le

lemma dA_self_bot {y : ℤ} (h : ∀ k : Fin l.size, l.site k ≠ y) : dA n m hor hor l y = ⊥ :=
  le_bot_iff.mp (dA_self_le fun k hk => absurd hk (h k))

lemma offer_le_dA_self (k : Fin l.size) :
    ((l.offer k : ℝ) : WithBot ℝ) ≤ dA n m hor hor l (l.site k) := by
  have h := dA_term_le (n := n) (m := m) (hor := hor) k hor (l.site k)
  rwa [pval_self, ite_eq_left rfl, add_zero] at h

lemma dJ_self (y : ℤ) : dJ n m hor hor l y = if y = l.j then (0 : WithBot ℝ) else ⊥ :=
  pval_self hor y l.j

/-- With the cut at the horizon the shift moves the entries of the list and nothing else. -/
lemma baseArr_self (hl : ∀ k : Fin l.size, l.site k < l.j) (x : ℤ) :
    baseArr n m hor hor l bp x =
      max (dA n m hor hor l (x+1)) (dJ n m hor hor l x + (bp : WithBot ℝ)) := by
  have key (y : ℤ) :
      (if labAt n m hor hor l bp y = some true then ⊥ else fArr n m hor hor l bp y) =
          dJ n m hor hor l y + (bp : WithBot ℝ) ∧
      (if labAt n m hor hor l bp y = some true then fArr n m hor hor l bp y else ⊥) =
        dA n m hor hor l y := by
    by_cases hy : y = l.j
    · have hA : dA n m hor hor l y = ⊥ := dA_self_bot fun k => by have := hl k; omega
      have hJ : dJ n m hor hor l y = 0 := by rw [dJ_self, ite_eq_left hy]
      have hF : fArr n m hor hor l bp y = (bp : WithBot ℝ) := by simp [fArr, hA, hJ]
      have hlab : labAt n m hor hor l bp y = some false := by simp [labAt, hF, hA, hJ]
      simp [hlab, hF, hA, hJ]
    · have hJ : dJ n m hor hor l y = ⊥ := by rw [dJ_self, ite_eq_right hy]
      have hF : fArr n m hor hor l bp y = dA n m hor hor l y := by simp [fArr, hJ]
      by_cases hA : dA n m hor hor l y = ⊥
      · have hlab : labAt n m hor hor l bp y = none := by simp [labAt, hF, hA]
        simp [hlab, hF, hA, hJ]
      · have hlab : labAt n m hor hor l bp y = some true := by simp [labAt, hF, hA, hJ]
        simp [hlab, hF, hJ]
  unfold baseArr shiftArr
  rw [(key x).1, (key (x+1)).2, max_comm]

theorem baseAtHor : BaseAtHor := by
  intro n m hn hor l bp hl
  have up : ∀ y : ℤ, baseArr n m hor hor l bp y + hMax n m hor y ≤
      max (mABotLeft n m hor l) (mJBot n m hor l + (bp : WithBot ℝ)) := by
    intro y
    rw [baseArr_self hl, wb_max_add]
    refine max_le_max ?_ ?_
    · rw [dA, wbSup_add _ (univ_fin_size_nonempty l)]
      refine Finset.sup_le fun k _ => ?_
      rw [pval_self]
      by_cases hk : y + 1 = l.site k
      · rw [ite_eq_left hk, add_zero, show y = l.site k - 1 by omega]
        exact Finset.le_sup (f := fun k : Fin l.size =>
          ((l.offer k : ℝ) : WithBot ℝ) + sMax n m hor (l.site k - 1)) (Finset.mem_univ k)
      · rw [ite_eq_right hk, WithBot.add_bot, WithBot.bot_add]; exact bot_le
    · rw [dJ_self]
      by_cases hy : y = l.j
      · rw [ite_eq_left hy, zero_add, add_comm, hy]; rfl
      · rw [ite_eq_right hy, WithBot.bot_add, WithBot.bot_add]; exact bot_le
  have hb : BddAbove (range fun y : ℤ => baseArr n m hor hor l bp y + hMax n m hor y) :=
    ⟨_, by rintro _ ⟨y, rfl⟩; exact up y⟩
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨y, rfl⟩
    exact up y
  · refine max_le (Finset.sup_le fun k _ => ?_) ?_
    · refine le_trans ?_ (le_csSup hb ⟨l.site k - 1, rfl⟩)
      dsimp only
      rw [baseArr_self hl, sub_add_cancel]
      exact add_le_add ((offer_le_dA_self k).trans (le_max_left _ _)) le_rfl
    · refine le_trans ?_ (le_csSup hb ⟨l.j, rfl⟩)
      dsimp only
      rw [baseArr_self hl, dJ_self, ite_eq_left rfl, zero_add, add_comm]
      exact add_le_add (le_max_right _ _) le_rfl

end TetrominoDeposition.Bar
