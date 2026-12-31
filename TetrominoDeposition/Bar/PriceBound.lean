/-
Le Chen. The two shift statements and the bound on the price integrand, for the upright bar.
Proofs of `ShiftSecond`, `ShiftFourth` and `PriceIntLeInd` (Bar/PriceTarget.lean).
The scores at a cut have finite support and the continuation is finite at every site, for any
marks, so the best total after a launch is at least each of its entries. Four such entries bound
the integrand; outside the span one of them beats the missing offer.
-/
module

public import TetrominoDeposition.Bar.PriceTarget
public import TetrominoDeposition.Cell.Stay
public import TetrominoDeposition.Exchange.PriceIdentity.UnshiftedMax

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace TetrominoDeposition.Bar

open Graphical Cell Exchange.PriceSample

/-! ### Launch, then shift -/

section Arrays

variable {σ ρ : ℝ} {F : ℤ → WithBot ℝ} {lab : ℤ → Option Bool} {x y z : ℤ} {a w : ℝ}

/-- An entry labelled by the list moves one site left. -/
lemma le_shift_left (h : lab (x+1) = some true) : F (x+1) ≤ shiftArr F lab x := by
  unfold shiftArr
  rw [ite_eq_left h]
  exact le_max_right _ _

/-- An entry labelled by the singleton keeps its site. -/
lemma le_shift_stay (h : lab x = some false) : F x ≤ shiftArr F lab x := by
  unfold shiftArr
  rw [h, ite_eq_right (by simp)]
  exact le_max_left _ _

lemma launchArr_self : launchArr σ ρ z F z = F z + (σ : WithBot ℝ) := by simp [launchArr]

lemma launchLab_self : launchLab ρ z F lab z = lab z := by simp [launchLab]

/-- A launch with `0 ≤ σ` lowers no score. -/
lemma le_launchArr (hσ : 0 ≤ σ) : F y ≤ launchArr σ ρ z F y := by
  unfold launchArr
  split_ifs with h1 h2
  · subst h1
    calc F y = F y + ((0:ℝ) : WithBot ℝ) := by simp
      _ ≤ _ := add_le_add_right (WithBot.coe_le_coe.mpr hσ) _
  · exact le_max_left _ _
  · exact le_rfl

/-- A label stays when the offer to its site does not win. -/
lemma launchLab_keep (h : ¬ F y < F z + (ρ : WithBot ℝ)) : launchLab ρ z F lab y = lab y := by
  unfold launchLab
  split_ifs <;> rfl

lemma not_offer (hz : F z = a) (hy : F y = w) (h : a + ρ ≤ w) :
    ¬ F y < F z + (ρ : WithBot ℝ) := by
  rw [hz, hy, ← WithBot.coe_add, WithBot.coe_lt_coe]
  exact h.not_gt

/-- The launch site keeps its label and gains `σ`; if it belongs to the list it moves left. -/
lemma self_left (ha : F z = a) (hl : lab z = some true) :
    ((a + σ : ℝ) : WithBot ℝ) ≤ shiftArr (launchArr σ ρ z F) (launchLab ρ z F lab) (z-1) := by
  have h := le_shift_left (F := launchArr σ ρ z F) (lab := launchLab ρ z F lab) (x := z-1)
    (by rw [sub_add_cancel, launchLab_self, hl])
  rwa [sub_add_cancel, launchArr_self, ha, ← WithBot.coe_add] at h

lemma self_stay (ha : F z = a) (hl : lab z = some false) :
    ((a + σ : ℝ) : WithBot ℝ) ≤ shiftArr (launchArr σ ρ z F) (launchLab ρ z F lab) z := by
  have h := le_shift_stay (F := launchArr σ ρ z F) (lab := launchLab ρ z F lab) (x := z)
    (by rw [launchLab_self, hl])
  rwa [launchArr_self, ha, ← WithBot.coe_add] at h

lemma support_launchArr :
    {y | launchArr σ ρ z F y ≠ ⊥} ⊆ {y | F y ≠ ⊥} ∪ {z-1, z, z+1} := by
  intro y hy
  by_contra h
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine hy ?_
  unfold launchArr
  rw [ite_eq_right h2, ite_eq_right (by tauto)]
  exact not_not.mp h0

lemma support_shiftArr : {y | shiftArr F lab y ≠ ⊥} ⊆ {y | F y ≠ ⊥} ∪ {y | F (y+1) ≠ ⊥} := by
  intro y hy
  by_contra h
  simp only [mem_union, not_or] at h
  have h1 : F y = ⊥ := not_not.mp h.1
  have h2 : F (y+1) = ⊥ := not_not.mp h.2
  exact hy (by simp [shiftArr, h1, h2])

end Arrays

theorem shiftSecond : ShiftSecond := by
  intro F lab z a w ha hw h hl
  have h1 := le_shift_stay (F := launchArr stay move z F) (lab := launchLab move z F lab)
    (x := z+1) (by rw [launchLab_keep (not_offer ha hw h.le), hl])
  rw [← hw]
  exact (le_launchArr (by norm_num [stay])).trans h1

theorem shiftFourth : ShiftFourth := by
  intro F lab z a w ha hw h hl
  have h1 := le_shift_left (F := launchArr stay move (z+1) F) (lab := launchLab move (z+1) F lab)
    (x := z-1) (by rw [sub_add_cancel, launchLab_keep (not_offer hw ha h.le), hl])
  rw [sub_add_cancel] at h1
  rw [← ha]
  exact (le_launchArr (by norm_num [stay])).trans h1

/-! ### Finite totals -/

section Totals

variable {n : Counts} {m : Marks} {r hor : Time} {l : Ordered.Offers} {bp : ℝ}

lemma pval_ne_bot_iff {s t : Time} {x y : ℤ} : pval n m s t x y ≠ ⊥ ↔ passage n m s t x y ≠ ⊥ := by
  unfold pval
  cases passage n m s t x y with
  | bot => exact ⟨fun h => (h rfl).elim, fun h => (h rfl).elim⟩
  | coe q => exact ⟨fun _ => WithBot.coe_ne_bot, fun _ => WithBot.coe_ne_bot⟩

lemma finite_pval (hn : good n) (s t : Time) (y : ℤ) : {x | pval n m s t x y ≠ ⊥}.Finite := by
  simp only [pval_ne_bot_iff]
  rcases le_or_gt s t with h | h
  · exact starts_finite hn h
  · refine (finite_singleton y).subset fun x hx => ?_
    by_contra hxy
    exact hx (by rw [Exchange.PriceTable.passage_le h.le, ite_eq_right (show ¬ x = y from hxy)])

lemma hMax_ne_bot (hn : good n) (y : ℤ) : hMax n m r y ≠ ⊥ := by
  have h0 : pval n m 0 r y y ≠ ⊥ := pval_ne_bot_iff.mpr fun h => by
    have h1 := passage_stay (b := m) (y := y) hn (bot_le : (0:Time) ≤ r)
    exact WithBot.coe_ne_bot (le_bot_iff.mp (h1.trans h.le))
  have hb : BddAbove (range fun x => pval n m 0 r x y) :=
    (Exchange.PriceIdentity.range_finite_of_support_finite (finite_pval hn 0 r y)).bddAbove
  exact fun h => h0 (le_bot_iff.mp (h ▸ le_csSup hb ⟨y, rfl⟩))

lemma coe_hMax (hn : good n) (y : ℤ) :
    ((WithBot.unbotD 0 (hMax n m r y) : ℝ) : WithBot ℝ) = hMax n m r y := by
  obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.mp (hMax_ne_bot (m := m) (r := r) hn y)
  rw [← hq]; rfl

lemma finite_fArr (hn : good n) : {y | fArr n m r hor l bp y ≠ ⊥}.Finite := by
  refine ((finite_iUnion fun k : Fin l.size => finite_pval (m := m) hn r hor (l.site k)).union
    (finite_pval (m := m) hn r hor l.j)).subset fun y hy => ?_
  by_contra h
  simp only [mem_union, mem_iUnion, not_or, not_exists] at h
  have h1 : ∀ k, pval n m r hor y (l.site k) = ⊥ := fun k => not_not.mp (h.1 k)
  have h2 : pval n m r hor y l.j = ⊥ := not_not.mp h.2
  exact hy (by simp [fArr, dA, dJ, h1, h2])

/-- The best total is at least each entry after launch and shift plus its continuation. -/
lemma le_gVal {σ ρ : ℝ} (hn : good n) {x y : ℤ} {v : ℝ}
    (h : (v : WithBot ℝ) ≤ shiftArr (launchArr σ ρ x (fArr n m r hor l bp))
      (launchLab ρ x (fArr n m r hor l bp) (labAt n m r hor l bp)) y) :
    v + WithBot.unbotD 0 (hMax n m r y) ≤ gVal σ ρ n m r hor l bp x := by
  set f := shiftArr (launchArr σ ρ x (fArr n m r hor l bp))
      (launchLab ρ x (fArr n m r hor l bp) (labAt n m r hor l bp)) with hf
  have h1 : {y | launchArr σ ρ x (fArr n m r hor l bp) y ≠ ⊥}.Finite :=
    ((finite_fArr hn).union (by simp)).subset support_launchArr
  have h2 : {y | f y + hMax n m r y ≠ ⊥}.Finite := by
    refine (h1.union (h1.preimage (add_left_injective (1:ℤ)).injOn)).subset fun y hy => ?_
    refine support_shiftArr (lab := launchLab ρ x (fArr n m r hor l bp) (labAt n m r hor l bp))
      (fun h0 => hy ?_)
    rw [show f y = ⊥ from h0, WithBot.bot_add]
  have h3 : ((v + WithBot.unbotD 0 (hMax n m r y) : ℝ) : WithBot ℝ) ≤
      sSup (range fun y => f y + hMax n m r y) := by
    rw [WithBot.coe_add, coe_hMax hn]
    exact (add_le_add_left h _).trans (le_csSup
      (Exchange.PriceIdentity.range_finite_of_support_finite h2).bddAbove ⟨y, rfl⟩)
  unfold gVal
  rw [← hf]
  obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.mp
    (fun h0 => WithBot.coe_ne_bot (le_bot_iff.mp (h3.trans h0.le)))
  rw [← hq] at h3 ⊢
  exact WithBot.coe_le_coe.mp h3

end Totals

/-! ### The integrand -/

/-- The arithmetic of one price: `p, q, s` are the continuations at `z-1, z, z+1`, the scores
are `a` and `j + β`, and the four `g` are the entries that survive. -/
lemma price_arith {a j β p q s T gA gB : ℝ}
    (hT : T = |a| + |j| + |p| + |q| + |s| + 3)
    (g1 : a + 4 + p ≤ gA) (g2 : a + 3 < j + β → j + β + s ≤ gA)
    (g3 : j + β + 4 + s ≤ gB) (g4 : j + β + 3 < a → a + p ≤ gB)
    (h1 : a + 3 ≠ j + β) (h2 : j + β + 3 ≠ a) :
    max (min (a+3) (j+β) + (if a + 3 > j + β then s else q) - gA) 0 +
      max (min a (j+β+3) + (if j + β + 3 > a then p else q) - gB) 0 ≤
      (Icc (-T) T).indicator (fun _ => 4*T) β := by
  have := neg_abs_le a; have := le_abs_self a
  have := neg_abs_le j; have := le_abs_self j
  have := neg_abs_le p; have := le_abs_self p
  have := neg_abs_le q; have := le_abs_self q
  have := neg_abs_le s; have := le_abs_self s
  have key : ∀ u v : ℝ, u ≤ 2*T → v ≤ 2*T → (β < -T → u ≤ 0 ∧ v ≤ 0) → (T < β → u ≤ 0 ∧ v ≤ 0) →
      max u 0 + max v 0 ≤ (Icc (-T) T).indicator (fun _ => 4*T) β := by
    intro u v hu hv hl hr
    have hT0 : 0 ≤ 2*T := by rw [hT]; positivity
    by_cases hm : β ∈ Icc (-T) T
    · rw [indicator_of_mem hm]
      linarith [max_le hu hT0, max_le hv hT0]
    · have h0 : u ≤ 0 ∧ v ≤ 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hm
        exact hm.elim hl hr
      rw [indicator_of_notMem hm, max_eq_right h0.1, max_eq_right h0.2, add_zero]
  rcases lt_or_gt_of_ne h1 with h | h
  · have g2 := g2 h
    rw [min_eq_left h.le, ite_eq_right h.not_gt, min_eq_left (by linarith : a ≤ j+β+3),
      ite_eq_left (by linarith : j + β + 3 > a)]
    refine key _ _ (by linarith) (by linarith) (fun _ => ?_) fun _ => ?_ <;>
      constructor <;> linarith
  · rw [min_eq_right h.le, ite_eq_left h]
    rcases lt_or_gt_of_ne h2 with h' | h'
    · have g4 := g4 h'
      rw [min_eq_right h'.le, ite_eq_right h'.not_gt]
      refine key _ _ (by linarith) (by linarith) (fun _ => ?_) fun _ => ?_ <;>
        constructor <;> linarith
    · rw [min_eq_left h'.le, ite_eq_left h']
      refine key _ _ (by linarith) (by linarith) (fun _ => ?_) fun _ => ?_ <;>
        constructor <;> linarith

theorem priceIntLeInd : PriceIntLeInd := by
  intro n b r hor l o bp hn ⟨h1, h2, h3, h4⟩
  generalize barMarks b = m at *
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h1)
  obtain ⟨j, hj⟩ : ∃ j : ℝ, (j : WithBot ℝ) = dJ n m r hor l (o.2+1) :=
    WithBot.ne_bot_iff_exists.mp fun h => by
      rw [h, WithBot.bot_add] at h2
      exact not_lt_bot h2
  have hF : fArr n m r hor l bp o.2 = (a : WithBot ℝ) := by
    unfold fArr; rw [max_eq_left h1.le, ha]
  have hG : fArr n m r hor l bp (o.2+1) = ((j+bp : ℝ) : WithBot ℝ) := by
    unfold fArr; rw [max_eq_right h2.le, ← hj, WithBot.coe_add]
  have lF : labAt n m r hor l bp o.2 = some true := by
    unfold labAt; rw [hF, ite_eq_right WithBot.coe_ne_bot, ite_eq_right h1.not_gt]
  have lG : labAt n m r hor l bp (o.2+1) = some false := by
    unfold labAt; rw [hG, ite_eq_right WithBot.coe_ne_bot, ite_eq_left h2]
  have hu : uVal n m r hor l o bp = a := by unfold uVal; rw [hF]; rfl
  have hw : wVal n m r hor l o bp = j + bp := by unfold wVal; rw [hG]; rfl
  have g1 := le_gVal hn (self_left (σ := stay) (ρ := move) hF lF)
  have g3 := le_gVal hn (self_stay (σ := stay) (ρ := move) hG lG)
  have g2 := fun h => le_gVal hn (shiftSecond _ _ _ _ _ hF hG h lG)
  have g4 := fun h => le_gVal hn (shiftFourth _ _ _ _ _ hF hG h lF)
  have hT : priceSpan move n m r hor l o = |a| + |j| + |WithBot.unbotD 0 (hMax n m r (o.2-1))| +
      |WithBot.unbotD 0 (hMax n m r o.2)| + |WithBot.unbotD 0 (hMax n m r (o.2+1))| + 3 := by
    unfold priceSpan move; rw [← ha, ← hj]; rfl
  rw [hu, hw] at h3 h4
  have h := price_arith hT g1 g2 g3 g4 h3 h4
  have e : ∀ (c : Prop) [Decidable c] (y y' : ℤ),
      WithBot.unbotD (0:ℝ) (hMax n m r (if c then y else y')) =
        if c then WithBot.unbotD 0 (hMax n m r y) else WithBot.unbotD 0 (hMax n m r y') := by
    intro c _ y y'; split_ifs <;> rfl
  simp only [priceInt, czVal, cz1Val, hu, hw, e]
  exact h

end TetrominoDeposition.Bar
