/-
Le Chen. The base total of the upright bar is constant between the rings of finitely many sites.
Proof of `BaseSteady` (Bar/BaseTarget.lean), for every contact.
At every cut the occupied sites lie in one finite box, given by the search depth at the
horizon. A path to a site of the box reads only the rings of finitely many sites.
-/
module

public import TetrominoDeposition.Bar.BaseTarget
public import TetrominoDeposition.Bar.PriceBound
public import TetrominoDeposition.Exchange.PriceIdentity.PosCutConst

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceIdentity (siteBoxRad winBoxAll site_mem_winBoxAll jSite_mem_winBoxAll)
open Exchange.PriceTable (passage_eq_right_end_good passage_eq_all_of_no_ring_good
  route_len_le_of_good)
open Speed.AffineTails (coneAnchors ringTimesSet)

variable {n : Counts} {m : Marks} {s t hor : Time} {l : Ordered.Offers} {bp : ℝ} {W : Finset ℤ}

/-- A path ends within four times the search depth of its output, for any marks. -/
lemma reach_box (hn : good n) {w y : ℤ} (hp : pval n m s hor w y ≠ ⊥) :
    |w - y| ≤ siteBoxRad n hor y := by
  have hne : (weightsAt n m s hor w y).Nonempty := by
    by_contra h
    refine pval_ne_bot_iff.mp hp ?_
    unfold passage
    rw [not_nonempty_iff_eq_empty.mp h]
    simp
  obtain ⟨q, cs, hcs⟩ := hne
  have h1 : |w - y| ≤ 4 * (cs.length : ℤ) := (route_bounds n m s hor y cs w q hcs).1
  have h2 : (cs.length : ℤ) ≤ (scoreDepth n y (initialWindow hor) .output : ℤ) := by
    exact_mod_cast route_len_le_of_good hn hcs
  unfold siteBoxRad
  linarith

lemma fArr_in_box (hn : good n) {y : ℤ} (hy : fArr n m s hor l bp y ≠ ⊥) :
    y ∈ winBoxAll n hor l := by
  by_contra hw
  simp only [winBoxAll, Exchange.PriceIdentity.winBoxA, Exchange.PriceIdentity.winBoxJ,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc, not_or,
    not_exists] at hw
  have hA : ∀ k, pval n m s hor y (l.site k) = ⊥ := fun k => by
    by_contra h
    have := abs_le.mp (reach_box hn h)
    exact hw.1 k ⟨by linarith [this.1], by linarith [this.2]⟩
  have hJ : pval n m s hor y l.j = ⊥ := by
    by_contra h
    have := abs_le.mp (reach_box hn h)
    exact hw.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  exact hy (by simp [fArr, dA, dJ, hA, hJ])

/-- The box, and the box one site to the left. -/
def steadyBox (n : Counts) (hor : Time) (l : Ordered.Offers) : Finset ℤ :=
  winBoxAll n hor l ∪ (winBoxAll n hor l).image (fun z => z - 1)

lemma baseArr_off_box (hn : good n) {y : ℤ} (hy : y ∉ steadyBox n hor l) :
    baseArr n m s hor l bp y = ⊥ := by
  by_contra h
  refine hy ?_
  rcases support_shiftArr h with h1 | h1
  · exact Finset.mem_union_left _ (fArr_in_box hn h1)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨y+1, fArr_in_box hn h1, by ring⟩)

section Quiet

variable (hn : good n) (hst : s ≤ t) (ht : t ≤ hor)
  (hq : ∀ r ∈ ringTimesSet n hor W, ¬ ((s : ℝ) < r ∧ r ≤ (t : ℝ)))
include hn hst ht hq

lemma pval_right_quiet (x : ℤ) {y : ℤ} (hy : y ∈ W) :
    pval n m s hor x y = pval n m t hor x y := by
  have h := passage_eq_all_of_no_ring_good (b := m) hn s.coe_nonneg
    (NNReal.coe_le_coe.mpr hst) (NNReal.coe_le_coe.mpr ht) hq x y hy
  rw [Real.toNNReal_coe, Real.toNNReal_coe] at h
  unfold pval
  rw [h]

lemma hMax_quiet {y : ℤ} (hy : y ∈ W) : hMax n m s y = hMax n m t y := by
  have h (x : ℤ) : pval n m 0 s x y = pval n m 0 t x y := by
    unfold pval
    rw [passage_eq_right_end_good (b := m) (a := 0) hn bot_le hst ht hq x y hy]
  exact congrArg sSup (congrArg range (funext h))

lemma baseArr_quiet (hA : ∀ k, l.site k ∈ W) (hJ : l.j ∈ W) :
    baseArr n m s hor l bp = baseArr n m t hor l bp := by
  have h1 : dA n m s hor l = dA n m t hor l := funext fun y =>
    Finset.sup_congr rfl fun k _ => by rw [pval_right_quiet hn hst ht hq y (hA k)]
  have h2 : dJ n m s hor l = dJ n m t hor l := funext fun y =>
    pval_right_quiet hn hst ht hq y hJ
  unfold baseArr labAt fArr
  rw [h1, h2]

end Quiet

theorem baseSteady : BaseSteady := by
  intro n m hn hor l
  refine ⟨coneAnchors n hor (steadyBox n hor l), fun s t hst ht hJ bp => ?_⟩
  have hq : ∀ r ∈ ringTimesSet n hor (steadyBox n hor l), ¬ ((s : ℝ) < r ∧ r ≤ (t : ℝ)) := by
    rintro _ ⟨v, ⟨-, a, ha, hv⟩, rfl⟩ ⟨h1, h2⟩
    exact hJ a ha v (NNReal.coe_lt_coe.mp h1) (NNReal.coe_le_coe.mp h2) hv
  have hW : baseArr n m s hor l bp = baseArr n m t hor l bp :=
    baseArr_quiet hn hst ht hq
      (fun k => Finset.mem_union_left _ (site_mem_winBoxAll n hor l k))
      (Finset.mem_union_left _ (jSite_mem_winBoxAll n hor l))
  unfold baseBot
  rw [hW]
  refine congrArg sSup (congrArg range (funext fun y => ?_))
  by_cases hy : y ∈ steadyBox n hor l
  · rw [hMax_quiet hn hst ht hq hy]
  · rw [baseArr_off_box hn hy, WithBot.bot_add, WithBot.bot_add]

end TetrominoDeposition.Bar
