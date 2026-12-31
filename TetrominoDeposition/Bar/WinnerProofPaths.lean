/-
Le Chen. T:sh-order, unit 9. One choice of maximizing list endpoint
works at every cut because the common rightmost parent rule preserves order.
All positions here refer to individual outputs until the list is optimized.
-/
module

public import TetrominoDeposition.Bar.WinnerProofCut
public import TetrominoDeposition.Cell.ParentClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar
open Graphical Cell

namespace Winner

variable {n : Counts} {s r t : Time} {x y w : ℤ}

def rightRule (n : Counts) (t : Time) : Parents :=
  barParents n (fun _ => true) 0 t (fun _ => 0) false (fun _ => true)

def atCut (n : Counts) (t : Time) (y : ℤ) (r : Time) : ℤ :=
  (selected n (rightRule n t) (Ioc r t) y).2.1

lemma legal (sel : BarParentSelection) (hn : good n) (t : Time) :
    Legal (fun _ => true) (rightRule n t) :=
  (sel n hn (fun _ => true) 0 t (fun _ => 0) false (fun _ => true)).1

lemma atCut_mono (sel : BarParentSelection) (hn : good n) (r t : Time) (hxy : x ≤ y) :
    atCut n t x r ≤ atCut n t y r :=
  compare_parents hn (legal sel hn t) (legal sel hn t) le_rfl bddAbove_Ioc hxy

lemma earlier (sel : BarParentSelection) (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t) (y : ℤ) :
    atCut n t y s = (selected n (rightRule n t) (Ioc s r) (atCut n t y r)).2.1 := by
  have h := parentPaths n hn _ _ (legal sel hn t) (Ioc s t) bddAbove_Ioc
  exact (h.2.2.2.2 (Ioc s r) (Ioc r t) (Ioc_union_Ioc_eq_Ioc hsr hrt).symm
    (fun _ hu _ hv => hu.2.trans_lt hv.1) y).2.1

lemma quiet (sel : BarParentSelection) (hn : good n) (t : Time)
    (h : ∀ u ∈ Ioc s r, ¬ring n y u) :
    (selected n (rightRule n t) (Ioc s r) y).2.1 = y := by
  have hf : follows n (rightRule n t) (Ioc s r) y [] := h
  rw [selected_end, ← (follows_iff hn (legal sel hn t) bddAbove_Ioc).mp hf]
  simp

lemma at_top (sel : BarParentSelection) (hn : good n) (t : Time) (y : ℤ) :
    atCut n t y t = y :=
  quiet sel hn t (fun _ hu => (hu.1.not_ge hu.2).elim)

/-- A site wins for the single output precisely when some actual
continuation from time zero gives the required total. -/
lemma sites (sel : BarParentSelection) (hn : good n) (hrt : r ≤ t) (y : ℤ) :
    IsGreatest {w | ∃ x, pval n edgeMarks 0 r x w + pval n edgeMarks r t w y =
      sMax n edgeMarks t y} (atCut n t y r) := by
  have h := selectedWinner sel n hn r t hrt y
  constructor
  · obtain ⟨x, hx⟩ := (free hn edgeMarks r (atCut n t y r)).1
    dsimp only at hx
    exact ⟨x, by rw [hx]; exact h.1⟩
  · rintro w ⟨x, hx⟩
    apply h.2
    exact le_antisymm (through hn hrt w y)
      (hx.symm.le.trans (add_le_add ((free hn edgeMarks r w).2 ⟨x, rfl⟩) le_rfl))

lemma singleton (sel : BarParentSelection) (hn : good n) (hrt : r ≤ t) (l : Ordered.Offers) :
    posJ n edgeMarks t l r = atCut n t l.j r :=
  (sites sel hn hrt l.j).csSup_eq

/-- Pick the rightmost output among the maximizing offers, including ties.
Its path represents the entire list simultaneously for all clock cuts. -/
lemma list_output (sel : BarParentSelection) (hn : good n) (t : Time) (l : Ordered.Offers) :
    ∃ k : Fin l.size, ∀ r ≤ t, posA n edgeMarks t l r = atCut n t (l.site k) r := by
  let value := fun k : Fin l.size =>
    ((l.offer k : ℝ) : WithBot ℝ) + sMax n edgeMarks t (l.site k)
  let winners := Finset.univ.filter (fun k => value k = mABot n edgeMarks t l)
  have nonempty : winners.Nonempty := by
    obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin l.size))
      ⟨⟨0, l.nonempty⟩, Finset.mem_univ _⟩ value
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, he.symm⟩⟩
  obtain ⟨k, hk, rightmost⟩ := Finset.exists_max_image winners l.site nonempty
  refine ⟨k, fun r hr => ?_⟩
  suffices h : IsGreatest (winSitesA n edgeMarks t l r) (atCut n t (l.site k) r) from
    h.csSup_eq
  constructor
  · obtain ⟨x, hx⟩ := (sites sel hn hr (l.site k)).1
    refine ⟨k, x, ?_⟩
    rw [add_assoc, hx]
    exact (Finset.mem_filter.mp hk).2
  · rintro w ⟨j, x, he⟩
    rw [add_assoc] at he
    have hb : pval n edgeMarks 0 r x w + pval n edgeMarks r t w (l.site j) ≤
        sMax n edgeMarks t (l.site j) :=
      ((pval_cut (m := edgeMarks) hn bot_le hr x (l.site j)).1 w).trans
        ((free hn edgeMarks t (l.site j)).2 ⟨x, rfl⟩)
    have he' : value j = mABot n edgeMarks t l :=
      le_antisymm (Finset.le_sup (f := value) (Finset.mem_univ j))
        (he.symm.le.trans (add_le_add le_rfl hb))
    have hj : j ∈ winners := Finset.mem_filter.mpr ⟨Finset.mem_univ j, he'⟩
    refine le_trans ((sites sel hn hr (l.site j)).2 ⟨x, ?_⟩)
      (atCut_mono sel hn r t (rightmost j hj))
    exact WithBot.add_left_cancel WithBot.coe_ne_bot (he.trans he'.symm)

end Winner

open Winner

theorem winnersOrdered (sel : BarParentSelection) : WinnersOrdered := by
  intro n hn t l hleft
  obtain ⟨k, ha⟩ := list_output sel hn t l
  have hj := fun r (hr : r ≤ t) => singleton sel hn hr l
  refine ⟨?_, ?_, ?_⟩
  · rw [ha t le_rfl, hj t le_rfl, at_top sel hn, at_top sel hn]
    exact hleft k
  · intro r hr
    rw [ha r hr, hj r hr]
    exact atCut_mono sel hn r t (hleft k).le
  · intro s r hsr hrt he
    rw [ha r hrt, hj r hrt] at he
    rw [ha s (hsr.trans hrt), hj s (hsr.trans hrt), earlier sel hn hsr hrt,
      earlier sel hn hsr hrt l.j, he]

namespace Winner

variable {n : Counts} {s r t : Time} {y : ℤ}

/-- Include one additional neighbour on either side for the step at a ring. -/
def box (n : Counts) (t : Time) (y : ℤ) : Set ℤ :=
  let D : ℤ := scoreDepth n y (initialWindow t) .output
  Icc (y - D - 1) (y + D + 1)

lemma box_mem (sel : BarParentSelection) (hn : good n) (hrt : r ≤ t) (y d : ℤ)
    (hd : -1 ≤ d ∧ d ≤ 1) : atCut n t y r + d ∈ box n t y := by
  have hw : sMax n edgeMarks r (atCut n t y r) +
      pval n edgeMarks r t (atCut n t y r) y = sMax n edgeMarks t y :=
    (selectedWinner sel n hn r t hrt y).1
  obtain ⟨p, hp, he, -⟩ := realize hn hrt hw
  have hq : p.2.2 ∈ weightsAt n edgeMarks r t (atCut n t y r) y := by
    rw [← he]
    exact ⟨p.1, hp⟩
  have h := reachBound n hn r t (atCut n t y r) y
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le (best_weight hn hrt hq)))
  have hb := abs_le.mp h
  unfold box
  exact mem_Icc.mpr (by omega)

/-- On a gap with no interior ring in the box, the right endpoint can
contribute only one move, from the site at that cut. -/
def OneStep (n : Counts) (R : Set Time) (s r : Time) (f : Time → ℤ) : Prop :=
  |f s - f r| ≤ 1 ∧ (f s ≠ f r → r ∈ R ∧ ring n (f r) r)

lemma one_step {R : Set Time} (sel : BarParentSelection) (hn : good n) (hsr : s < r) (hrt : r ≤ t)
    (mem : ∀ z ∈ box n t y, ring n z r → r ∈ R)
    (avoid : ∀ z ∈ box n t y, ∀ u ∈ Ioo s r, ¬ring n z u) :
    OneStep n R s r (atCut n t y) := by
  let z := atCut n t y r
  let C := rightRule n t
  have hc := legal sel hn t
  have hz : z ∈ box n t y := by simpa [z] using box_mem sel hn hrt y 0 (by omega)
  have cut := earlier sel hn hsr.le hrt y
  by_cases h : ring n z r
  · let d := C (z, Function.leftLim (n z) r)
    have hd : -1 ≤ d ∧ d ≤ 1 := legal_move hc _
    have hf : follows n C (Ioc s r) z [d] := by
      refine ⟨r, ⟨hsr, le_rfl⟩, h, fun _ hv _ => hv.2, rfl, ?_⟩
      exact fun u hu => avoid (z+d) (box_mem sel hn hrt y d hd) u ⟨hu.1.1, hu.2⟩
    have he : atCut n t y s = z + d := by
      rw [cut, selected_end, ← (follows_iff hn hc bddAbove_Ioc).mp hf]
      exact congrArg (z + ·) List.sum_singleton
    refine ⟨?_, fun _ => ⟨mem z hz h, h⟩⟩
    change |atCut n t y s - z| ≤ 1
    rw [he, add_sub_cancel_left, abs_le]
    exact hd
  · have hq : ∀ u ∈ Ioc s r, ¬ring n z u := by
      intro u hu
      rcases hu.2.eq_or_lt with he | hl
      · exact he.symm ▸ h
      · exact avoid z hz u ⟨hu.1, hl⟩
    have he : atCut n t y s = atCut n t y r := cut.trans (quiet sel hn t hq)
    exact ⟨by rw [he]; simp, fun hne => (hne he).elim⟩

/-- The two selected paths have one common finite set of possible changes.
Keeping the one-step conclusion also treats gaps ending exactly at a ring. -/
lemma steps (sel : BarParentSelection) (hn : good n) (t : Time) (l : Ordered.Offers) :
    ∃ R : Set Time, R.Finite ∧ (∀ u ∈ R, u ≤ t ∧ ∃ z, ring n z u) ∧
      ∀ s r : Time, s < r → r ≤ t → (∀ u ∈ R, u ∉ Ioo s r) →
        OneStep n R s r (posA n edgeMarks t l) ∧ OneStep n R s r (posJ n edgeMarks t l) := by
  obtain ⟨k, ha⟩ := list_output sel hn t l
  let X := box n t (l.site k) ∪ box n t l.j
  have hX : X.Finite := (finite_Icc _ _).union (finite_Icc _ _)
  let R := ⋃ z ∈ X, {u | u ≤ t ∧ ring n z u}
  refine ⟨R, hX.biUnion (fun z _ => (hn.1 z).2.2.2.1 t), ?_, ?_⟩
  · intro u hu
    obtain ⟨z, -, ht, hring⟩ := mem_iUnion₂.mp hu
    exact ⟨ht, z, hring⟩
  · intro s r hsr hrt hgap
    have hst := hsr.le.trans hrt
    have quietX (z : ℤ) (hz : z ∈ X) (u : Time) (hu : u ∈ Ioo s r) : ¬ring n z u :=
      fun hr => hgap u (mem_iUnion₂.mpr ⟨z, hz, hu.2.le.trans hrt, hr⟩) hu
    unfold OneStep
    rw [ha s hst, ha r hrt, singleton sel hn hst l, singleton sel hn hrt l]
    have stepX (y : ℤ) (hy : box n t y ⊆ X) : OneStep n R s r (atCut n t y) :=
      one_step sel hn hsr hrt
        (fun z hz hr => mem_iUnion₂.mpr ⟨z, hy hz, hrt, hr⟩)
        (fun z hz => quietX z (hy hz))
    exact ⟨stepX _ subset_union_left, stepX _ subset_union_right⟩

end Winner

theorem winnersPiecewise (sel : BarParentSelection) : WinnersPiecewise := by
  intro n hn t l
  obtain ⟨R, fin, hrs, step⟩ := steps sel hn t l
  refine ⟨R, fin, hrs, ?_⟩
  intro s r hsr hrt gap
  rcases hsr.eq_or_lt with rfl | hlt
  · exact ⟨rfl, rfl⟩
  have hr : r ∉ R := fun h => gap r h ⟨hlt, le_rfl⟩
  obtain ⟨ha, hj⟩ := step s r hlt hrt (fun u hu h => gap u hu ⟨h.1, h.2.le⟩)
  exact ⟨Classical.byContradiction fun h => hr (ha.2 h).1, Classical.byContradiction fun h => hr (hj.2 h).1⟩

end TetrominoDeposition.Bar
