/-
Le Chen. The translated maximum when the cut is at the start: every start of the list A
has moved one site to the left.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.UnshiftedMax
public import TetrominoDeposition.Exchange.PriceIdentity.KBot

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

variable {n : Counts} {b : Bits} {hor : Time} {l : Ordered.Offers} {bp : ℝ}

/-- The largest offer of the list A with every start moved one site to the left. -/
def mALeft (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) : WithBot ℝ :=
  Finset.univ.sup (fun k : Fin l.size =>
    ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k - 1))

lemma dA_self_site_le (k : Fin l.size) :
    ((l.offer k : ℝ) : WithBot ℝ) ≤ PriceSample.dA n b hor hor l (l.site k) := by
  have h : ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.pval n b hor hor (l.site k) (l.site k) ≤
      PriceSample.dA n b hor hor l (l.site k) :=
    Finset.le_sup (f := fun k' : Fin l.size =>
      ((l.offer k' : ℝ) : WithBot ℝ) + PriceSample.pval n b hor hor (l.site k) (l.site k'))
      (Finset.mem_univ k)
  rwa [pval_self_eq, ite_eq_left rfl, add_zero] at h

lemma dA_self_le {y : ℤ} {c : WithBot ℝ}
    (h : ∀ k : Fin l.size, l.site k = y → ((l.offer k : ℝ) : WithBot ℝ) ≤ c) :
    PriceSample.dA n b hor hor l y ≤ c := by
  refine Finset.sup_le fun k _ => ?_
  rw [pval_self_eq]
  by_cases hk : y = l.site k
  · rw [ite_eq_left hk, add_zero]; exact h k hk.symm
  · rw [ite_eq_right hk, WithBot.add_bot]; exact bot_le

lemma dA_self_eq_bot {y : ℤ} (h : ∀ k : Fin l.size, l.site k ≠ y) :
    PriceSample.dA n b hor hor l y = ⊥ :=
  le_bot_iff.mp (dA_self_le fun k hk => absurd hk (h k))

lemma dJ_self (y : ℤ) :
    PriceSample.dJ n b hor hor l y = if y = l.j then (0 : WithBot ℝ) else ⊥ :=
  pval_self_eq hor y l.j

/-- With the cut at the start, translation moves the entries of A and nothing else. -/
lemma shiftArr_self (hl : ∀ k : Fin l.size, l.site k < l.j) (x : ℤ) :
    PriceSample.shiftArr (PriceSample.fArr n b hor hor l bp)
        (PriceSample.labAt n b hor hor l bp) x =
      max (PriceSample.dA n b hor hor l (x + 1))
        (PriceSample.dJ n b hor hor l x + (bp : WithBot ℝ)) := by
  have key (y : ℤ) :
      (if PriceSample.labAt n b hor hor l bp y = some true then ⊥
        else PriceSample.fArr n b hor hor l bp y) =
          PriceSample.dJ n b hor hor l y + (bp : WithBot ℝ) ∧
      (if PriceSample.labAt n b hor hor l bp y = some true then
        PriceSample.fArr n b hor hor l bp y else ⊥) = PriceSample.dA n b hor hor l y := by
    by_cases hy : y = l.j
    · have hA : PriceSample.dA n b hor hor l y = ⊥ :=
        dA_self_eq_bot fun k => by have := hl k; omega
      have hJ : PriceSample.dJ n b hor hor l y = 0 := by rw [dJ_self, ite_eq_left hy]
      have hF : PriceSample.fArr n b hor hor l bp y = (bp : WithBot ℝ) := by
        simp [PriceSample.fArr, hA, hJ]
      have hlab : PriceSample.labAt n b hor hor l bp y = some false := by
        simp [PriceSample.labAt, hF, hA, hJ]
      simp [hlab, hF, hA, hJ]
    · have hJ : PriceSample.dJ n b hor hor l y = ⊥ := by rw [dJ_self, ite_eq_right hy]
      have hF : PriceSample.fArr n b hor hor l bp y = PriceSample.dA n b hor hor l y := by
        simp [PriceSample.fArr, hJ]
      by_cases hA : PriceSample.dA n b hor hor l y = ⊥
      · have hlab : PriceSample.labAt n b hor hor l bp y = none := by
          simp [PriceSample.labAt, hF, hA]
        simp [hlab, hF, hA, hJ]
      · have hlab : PriceSample.labAt n b hor hor l bp y = some true := by
          simp [PriceSample.labAt, hF, hA, hJ]
        simp [hlab, hF, hJ]
  unfold PriceSample.shiftArr
  rw [(key x).1, (key (x + 1)).2, max_comm]

/-- The translated maximum with the cut at the start. -/
lemma gBot_hor (hn : good n) (hl : ∀ k : Fin l.size, l.site k < l.j) :
    gBot n b hor hor l bp =
      max (mALeft n b hor l) (PriceSample.mJBot n b hor l + (bp : WithBot ℝ)) := by
  refine (gBot_isGreatest_of_good hn l bp).unique ⟨?_, ?_⟩
  · -- the value is attained
    rcases le_total (mALeft n b hor l) (PriceSample.mJBot n b hor l + (bp : WithBot ℝ)) with h | h
    · refine ⟨l.j, ?_⟩
      have hA : PriceSample.dA n b hor hor l (l.j + 1) = ⊥ :=
        dA_self_eq_bot fun k => by have := hl k; omega
      dsimp only
      rw [shiftArr_self hl, max_eq_right h, hA, max_eq_right bot_le, dJ_self, ite_eq_left rfl,
        zero_add, add_comm, hMax_eq_sMax]
      rfl
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ (univ_fin_size_nonempty l)
        (fun k : Fin l.size =>
          ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k - 1))
      refine ⟨l.site k - 1, ?_⟩
      dsimp only
      rw [max_eq_left h]
      apply le_antisymm
      · rw [shiftArr_self hl, wb_max_add, sub_add_cancel]
        have hJ : PriceSample.dJ n b hor hor l (l.site k - 1) = ⊥ := by
          rw [dJ_self, ite_eq_right (by have := hl k; omega)]
        rw [hJ, WithBot.bot_add, WithBot.bot_add, max_eq_left bot_le, PriceSample.dA,
          wbSup_add _ (univ_fin_size_nonempty l)]
        refine Finset.sup_le fun k' _ => ?_
        rw [pval_self_eq]
        by_cases hkk : l.site k = l.site k'
        · rw [ite_eq_left hkk, add_zero, hMax_eq_sMax, hkk]
          exact Finset.le_sup (f := fun k : Fin l.size =>
            ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k - 1))
            (Finset.mem_univ k')
        · rw [ite_eq_right hkk, WithBot.add_bot, WithBot.bot_add]; exact bot_le
      · rw [shiftArr_self hl, sub_add_cancel, hMax_eq_sMax, mALeft, hk]
        exact add_le_add ((dA_self_site_le k).trans (le_max_left _ _)) le_rfl
  · -- the value is an upper bound
    rintro _ ⟨y, rfl⟩
    dsimp only
    rw [shiftArr_self hl, wb_max_add, hMax_eq_sMax]
    refine max_le_max ?_ ?_
    · rw [PriceSample.dA, wbSup_add _ (univ_fin_size_nonempty l)]
      refine Finset.sup_le fun k _ => ?_
      rw [pval_self_eq]
      by_cases hk : y + 1 = l.site k
      · rw [ite_eq_left hk, add_zero, show y = l.site k - 1 by omega]
        exact Finset.le_sup (f := fun k : Fin l.size =>
          ((l.offer k : ℝ) : WithBot ℝ) + PriceSample.sMax n b hor (l.site k - 1))
          (Finset.mem_univ k)
      · rw [ite_eq_right hk, WithBot.add_bot, WithBot.bot_add]; exact bot_le
    · rw [dJ_self]
      by_cases hy : y = l.j
      · rw [ite_eq_left hy, zero_add, add_comm, hy]; rfl
      · rw [ite_eq_right hy, WithBot.bot_add, WithBot.bot_add]; exact bot_le

end TetrominoDeposition.Exchange.PriceIdentity
