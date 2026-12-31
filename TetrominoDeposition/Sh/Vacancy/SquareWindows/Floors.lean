/- Le Chen. X4, B5. Square windows, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Updated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy.SquareWindows
open Graphical Shells Anchor

variable {s t : Trial} {V : Windows} {L : ℝ} {a : Bool → ℝ} {h : ℝ}
  {j x : ℤ} {β : ℝ}

lemma Above.strict (l l' : ℝ) {b b' : WithBot ℝ} (e : Above l l' b b') (r : ℝ)
    (hr : 0 ≤ r) (hb : (↑(l+r) : WithBot ℝ) < b) :
    (↑(l'+r) : WithBot ℝ) < b' := by
  by_contra! h'
  have z := e.symm.le h' (by linarith)
  rw [show l'+r-l'+l = l+r by ring] at z
  exact hb.not_ge z

def gap (s : Trial) (β L : ℝ) (j : ℤ) :=
  max (first (dataAt s) (priceAt s β) (s.o.2+j)) (floorAt s β L) - floorAt s β L

lemma gap_nn (s : Trial) (β L : ℝ) (j : ℤ) : 0 ≤ gap s β L j :=
  sub_nonneg.mpr (le_max_right _ _)

lemma over (hs : s.Valid) (j : ℤ) (β L r : ℝ) (hr : 0 ≤ r) :
    r < gap s β L j ↔
    ∃ x, (↑(floorBid s β L (toSite s β j x) + r) : WithBot ℝ) < fullBid s β j x := by
  have hc := Observe.face_span s.T s.o.1
  have hd : BoundedRows (dataAt s) := bounded hs.1 s.A s.B hc.1 hc.2
  rw [gap,lt_sub_iff_add_lt,lt_max_iff,or_iff_left (by linarith :
    ¬ r + floorAt s β L < floorAt s β L),first,lt_base (hd.up (s.o.2+j))]
  have he (x : ℤ) :
      (↑(r + floorAt s β L) : WithBot ℝ) <
          combined (up s j) (priceAt s β) (s.o.2+x) +
            (up s j).H (dest (up s j) (priceAt s β) (s.o.2+x)) ↔
        (↑(floorBid s β L (toSite s β j x) + r) : WithBot ℝ) < fullBid s β j x := by
    rw [shift_site,floorBid]
    let k := s.o.2 + toSite s β j x
    obtain ⟨u,eu⟩ := WithBot.ne_bot_iff_exists.mp (hd.cont k)
    change (↑(r + floorAt s β L) : WithBot ℝ) < fullBid s β j x + (dataAt s).H k ↔
      (↑(floorAt s β L - ((dataAt s).H k).unbotD 0 + r) : WithBot ℝ) < fullBid s β j x
    rw [← eu]
    cases fullBid s β j x with
    | bot => simp
    | coe b =>
      change (↑(r + floorAt s β L) : WithBot ℝ) < ↑b + ↑u ↔
        (↑(floorAt s β L - u + r) : WithBot ℝ) < ↑b
      rw [← WithBot.coe_add,WithBot.coe_lt_coe,WithBot.coe_lt_coe]
      constructor <;> intro z <;> linarith
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i - s.o.2,(he _).mp ?_⟩
    rw [show s.o.2 + (i - s.o.2) = i by omega]
    exact hi
  rintro ⟨x,hx⟩
  exact ⟨_,(he x).mpr hx⟩

lemma Link.gap_le (d : Link s t V L a h) (hL : 1 ≤ L) (hj : j = 0 ∨ j = 1)
    (β : ℝ) : gap s β L j ≤ gap t β L j := by
  by_contra! lt
  have hr := gap_nn t β L j
  obtain ⟨x,hx⟩ := (over d.left j β L _ hr).mp lt
  have hy : toSite s β j x = x ∨ toSite s β j x = x-1 := by unfold toSite; split <;> simp
  have vis : (↑(floorBid s β L (toSite s β j x)) : WithBot ℝ) ≤ fullBid s β j x :=
    (WithBot.coe_le_coe.mpr (le_add_of_nonneg_right hr)).trans hx.le
  obtain ⟨e,eq⟩ := d.winner hL hj hy vis
  apply lt_irrefl (gap t β L j)
  refine (over d.right j β L _ hr).mpr ⟨x,?_⟩
  rw [eq]
  exact Above.strict _ _ e _ hr hx

lemma Link.gap_eq (d : Link s t V L a h) (hL : 1 ≤ L) (hj : j = 0 ∨ j = 1)
    (β : ℝ) : gap t β L j = gap s β L j :=
  le_antisymm (d.symm.gap_le hL hj β) (d.gap_le hL hj β)

end TetrominoDeposition.Sh.Vacancy.SquareWindows
