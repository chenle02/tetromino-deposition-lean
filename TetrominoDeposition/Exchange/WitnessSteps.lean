/-
Le Chen. Deterministic part. The free continuation lies between zero and the number of
steps at the sites near the reach, and a cut with an arrival is reached. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WitnessPrice
public import TetrominoDeposition.Exchange.CutsSizes
public import TetrominoDeposition.Exchange.CutsCounted

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace TetrominoDeposition.Exchange.Weights

open Shells PriceSample PriceTable Sizes
open Graphical (chain_mono)
open Graphical (Counts good Time Route chain)

variable {n : Counts} {b : Cell.Bits} {r s hor : Time} {l : Ordered.Offers} {x y : ℤ}

/-- A step has reward at most one. -/
lemma route_reward {w : Set Time} {cs : List ℤ} {q : ℤ}
    (h : Route n (Cell.marks b) s x w cs y q) : q ≤ cs.length := by
  induction h with
  | stop _ => simp
  | @step x w u a g c rest y z hu hf hit _ hr _ ih =>
    obtain ⟨-,rfl⟩ := hf
    obtain ⟨h1,-,h3⟩ := Cell.cell_data (b (a,Function.leftLim (n a) u))
    have h4 : x - a = 0 := by
      have : x - a ∈ Graphical.footprint (Cell.cell (b (a,Function.leftLim (n a) u))) := hit
      rwa [h1,Finset.mem_singleton] at this
    have h5 : Graphical.weight (Cell.marks b (a,Function.leftLim (n a) u)) (x-a) c ≤ 1 := by
      rw [h4]
      exact (h3 c hr).trans_le (by split_ifs <;> simp)
    push_cast [List.length_cons]
    omega

/-- The value of a passage is the greatest reward of its routes. -/
lemma passage_greatest (hn : good n) (h : s ≤ r) {q : ℤ}
    (hq : Cell.passage n (Cell.marks b) s r x y = q) :
    IsGreatest (Cell.weightsAt n (Cell.marks b) s r x y) q := by
  obtain ⟨U,-,hU⟩ := Cell.passageComposition
  exact (((((hU n hn (Cell.marks b)).2 s r h y).2.2.1 x).2.1) q).mp hq

/-- The continuation is attained by a route. -/
lemma cont_route (hn : good n) (b : Cell.Bits) (r : Time) (y : ℤ) :
    ∃ cs x, ∃ q : ℤ, Route n (Cell.marks b) 0 y (Ioc 0 r) cs x q ∧ cont n b r y = q := by
  obtain ⟨x,hx⟩ := sMax_attained (b := b) (hor := r) hn y
  have hc : sMax n b r y = ((cont n b r y:ℝ):WithBot ℝ) := cont_coe hn y
  rw [hc] at hx
  cases hq : Cell.passage n (Cell.marks b) 0 r x y with
  | bot =>
    unfold pval at hx
    rw [hq] at hx
    exact absurd hx WithBot.coe_ne_bot
  | coe q =>
    obtain ⟨⟨cs,h⟩,-⟩ := passage_greatest hn bot_le hq
    unfold pval at hx
    rw [hq] at hx
    exact ⟨cs,x,q,h,WithBot.coe_injective hx⟩

/-- Every route is a lower bound. -/
lemma le_cont (hn : good n) {cs : List ℤ} {q : ℤ}
    (h : Route n (Cell.marks b) 0 y (Ioc 0 r) cs x q) : (q:ℝ) ≤ cont n b r y := by
  have h1 := pval_le_sMax (b := b) (hor := r) hn x y
  have hc : sMax n b r y = ((cont n b r y:ℝ):WithBot ℝ) := cont_coe hn y
  rw [hc] at h1
  cases hq : Cell.passage n (Cell.marks b) 0 r x y with
  | bot =>
    refine absurd hq ?_
    have hne : (Cell.weightsAt n (Cell.marks b) 0 r x y).Nonempty := ⟨q,cs,h⟩
    simp [Cell.passage,hne]
  | coe v =>
    have h2 : q ≤ v := (passage_greatest hn bot_le hq).2 ⟨cs,h⟩
    unfold pval at h1
    rw [hq] at h1
    exact (Int.cast_le.mpr h2).trans (WithBot.coe_le_coe.mp h1)

lemma cont_nonneg (hn : good n) : 0 ≤ cont n b r y := by
  have h : (0 : WithBot ℤ) ≤ Cell.passage n (Cell.marks b) 0 r y y :=
    Cell.passage_stay hn (bot_le : (0:Time) ≤ r)
  cases hq : Cell.passage n (Cell.marks b) 0 r y y with
  | bot => rw [hq] at h; exact absurd (le_bot_iff.mp h) WithBot.coe_ne_bot
  | coe q =>
    rw [hq] at h
    obtain ⟨⟨cs,h1⟩,-⟩ := passage_greatest hn bot_le hq
    have h2 : (0:ℤ) ≤ q := WithBot.coe_le_coe.mp h
    exact (Int.cast_nonneg h2).trans (le_cont hn h1)

/-- The chain lengths in the definition of the steps are bounded. -/
lemma steps_bdd (hn : good n) (R : ℝ) : BddAbove {v : ℝ | ∃ (sR tR : ℚ) (x : ℤ) (k : ℕ),
    0 ≤ (sR : ℝ) ∧ (sR : ℝ) ≤ (tR : ℝ) ∧ (tR : ℝ) ≤ hor ∧ |(x : ℝ)| ≤ R ∧
    chain n (Real.toNNReal (sR : ℝ)) (k + 1) x
      (Ioc (Real.toNNReal (sR : ℝ)) (Real.toNNReal (tR : ℝ))) ∧ v = ((k + 1 : ℕ) : ℝ)} := by
  choose k hk using fun x => hn.2 0 hor bot_le x
  refine ⟨∑ z ∈ Finset.Icc (-⌊R⌋) ⌊R⌋,(k z:ℝ),?_⟩
  rintro _ ⟨sR,tR,x,m,-,-,h2,hx,hc,rfl⟩
  have hm : m+1 ≤ k x := by
    by_contra h
    exact hk x (chain_mono (chain_early (chain_short hc (Nat.succ_le_of_lt (not_le.mp h)))
      zero_le) (Ioc_subset_Ioc zero_le (Real.toNNReal_le_iff_le_coe.mpr h2)))
  obtain ⟨ha,hb⟩ := abs_le.mp hx
  have h3 : x ≤ ⌊R⌋ := Int.le_floor.mpr hb
  have h4 : -x ≤ ⌊R⌋ := Int.le_floor.mpr (by push_cast; linarith)
  exact (Nat.cast_le.mpr hm).trans (Finset.single_le_sum (f := fun z => (k z:ℝ))
    (fun z _ => Nat.cast_nonneg _) (Finset.mem_Icc.mpr ⟨by omega,h3⟩))

lemma steps_nonneg : 0 ≤ stepsVal n b hor hor l := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨-,-,-,k,-,-,-,-,-,rfl⟩
  exact Nat.cast_nonneg _

/-- The continuation is at most the number of steps. -/
lemma cont_le_steps (hn : good n) (hr : r < hor) (hy : |(y:ℝ)| ≤ reachVal n b hor hor l + 5) :
    cont n b r y ≤ stepsVal n b hor hor l := by
  obtain ⟨cs,x,q,h,e⟩ := cont_route hn b r y
  rw [e]
  have h1 := route_reward h
  obtain ⟨h2,-⟩ := route_chain h
  rcases hc : cs.length with _ | k
  · rw [hc] at h1
    exact (Int.cast_nonpos.mpr (by simpa using h1)).trans steps_nonneg
  · rw [hc] at h1 h2
    obtain ⟨t,t1,t2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hr)
    have h3 : (q:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast h1
    refine h3.trans (le_csSup (steps_bdd hn _) ⟨0,t,y,k,by simp,?_,t2.le,hy,?_,rfl⟩)
    · rw [Rat.cast_zero]; exact r.coe_nonneg.trans t1.le
    · rw [Rat.cast_zero,Real.toNNReal_zero]
      exact chain_mono h2 (Ioc_subset_Ioc_right (NNReal.le_toNNReal_of_coe_le t1.le))

/-- A site with an arrival is reached. -/
lemma reached (hn : good n) (hr : r < hor) (h : dA n b r hor l y ≠ ⊥) :
    |(y:ℝ)| ≤ reachVal n b hor hor l := by
  obtain ⟨k,p,h1,-⟩ := dA_attained hn hr.le h
  obtain ⟨q,x,h2,-⟩ := exit_attained hn b r y
  obtain ⟨w1,-,w3⟩ := join_at h1 h2
  have := site_reach (l := l) hn (whole_iff.mpr w1.1) (.inr ⟨k,w1.2.1.symm⟩) hr
  rwa [w3] at this

/-- The differences near a reached site are at most the number of steps. -/
lemma flat_steps (hn : good n) (hr : r < hor) (hy : |(y:ℝ)| ≤ reachVal n b hor hor l) :
    Flat n b r y (stepsVal n b hor hor l) := by
  obtain ⟨h1,h2⟩ := abs_le.mp hy
  have a1 := cont_le_steps (b := b) (l := l) (y := y-1) hn hr
    (abs_le.mpr ⟨by push_cast; linarith,by push_cast; linarith⟩)
  have a2 := cont_le_steps (b := b) (l := l) (y := y) hn hr (by linarith)
  have a3 := cont_le_steps (b := b) (l := l) (y := y+1) hn hr
    (abs_le.mpr ⟨by push_cast; linarith,by push_cast; linarith⟩)
  have b1 := cont_nonneg (b := b) (r := r) (y := y-1) hn
  have b2 := cont_nonneg (b := b) (r := r) (y := y) hn
  have b3 := cont_nonneg (b := b) (r := r) (y := y+1) hn
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end TetrominoDeposition.Exchange.Weights
