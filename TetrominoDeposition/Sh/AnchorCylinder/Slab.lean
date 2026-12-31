/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Sections
public import TetrominoDeposition.Cell.SlabRedrawReal
public import TetrominoDeposition.Mix.PathSumCount

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace LocalPrice

open Cell Cell.Competition Cell.BoxRedraw
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : Counts} {J : Set ℤ} {a b : Time}

/- Adapted from AnchorTestCount/PatchLaw. Here the spatial set can be the whole line. The
clock formula uses independent increments on (a,b], then quietness at a extends it to [a,b]. -/
def mix (J : Set ℤ) (a b : Time) (m n : Counts) : Counts :=
  countsOf (redraw J a b (fieldOf m allSticky) (fieldOf n allSticky))

lemma mix_on (hab : a ≤ b) (hm : regular m) (hn : regular n)
    {i : ℤ} (hi : i ∈ J) (t : Time) :
    mix J a b m n i t = m i (min t a) +
      (n i (max a (min t b)) - n i a) + (m i (max t b) - m i b) := by
  let x := fieldOf m allSticky
  let y := fieldOf n allSticky
  have hx := field_sites hm allSticky
  have hy := field_sites hn allSticky
  have ex (s : Time) : m i s = x (i,true) s + x (i,false) s :=
    congrFun (congrFun (countsOf_field hm allSticky).symm i) s
  have ey (s : Time) : n i s = y (i,true) s + y (i,false) s :=
    congrFun (congrFun (countsOf_field hn allSticky).symm i) s
  unfold mix countsOf
  rw [redraw_on hab (hx (i,true)).1 hi,redraw_on hab (hx (i,false)).1 hi,
    ex (min t a),ey (max a (min t b)),ey a,ex (max t b),ex b]
  have hp (e : Bool) : x (i,e) b ≤ x (i,e) (max t b) := (hx _).2.1 (le_max_right _ _)
  have hq (e : Bool) : y (i,e) a ≤ y (i,e) (max a (min t b)) := (hy _).2.1 (le_max_left _ _)
  have := hp true
  have := hp false
  have := hq true
  have := hq false
  dsimp [x,y] at *
  omega

lemma mix_ring (hab : a ≤ b) (hm : regular m) (hn : regular n)
    (qm : ∀ i, ¬ring m i a) (qn : ∀ i, ¬ring n i a) (hg : good (mix J a b m n))
    (i : ℤ) (t : Time) :
    ring (mix J a b m n) i t ↔ if i ∈ J ∧ t ∈ Icc a b then ring n i t else ring m i t := by
  by_cases hi : i ∈ J
  swap
  · have hx := field_sites hm allSticky
    have e : mix J a b m n i = m i := by
      funext v
      unfold mix countsOf
      rw [redraw_off (hx (i,true)).1 hi,redraw_off (hx (i,false)).1 hi]
      exact congrFun (congrFun (countsOf_field hm allSticky) i) v
    simp only [hi,false_and,ite_false,ring,e]
  by_cases ht : 0 < t
  swap
  · split <;> simp [ring,ht]
  let p := mix J a b m n
  have eqRing (z : Counts) (hz : regular z) (l : Time) (hl : l < t) (c d : ℕ)
      (he : ∀ v, l ≤ v → v ≤ t → p i v + c = d + z i v) : ring p i t ↔ ring z i t := by
    have hs := Slab.left_shift (hg.1 i).2.1 (hz i).2.1 hl (c := c) (d := d)
      (fun v hv hvt => he v hv hvt.le)
    have h := he t hl.le le_rfl
    change leftLim (p i) t + c = d + leftLim (z i) t at hs
    simp only [ring,ht,true_and]
    omega
  have e (v : Time) : p i v = m i (min v a) +
      (n i (max a (min v b)) - n i a) + (m i (max v b) - m i b) := mix_on hab hm hn hi v
  rcases le_or_gt t a with h|h
  · have hh := eqRing m hm 0 ht 0 0 fun v _ hv => by
      have va := hv.trans h
      simp [e,min_eq_left va,min_eq_left (va.trans hab),max_eq_left va,
        max_eq_right (va.trans hab)]
    change ring p i t ↔ _
    rw [hh]
    split
    · rename_i he
      rw [h.antisymm he.2.1]
      exact iff_of_false (qm i) (qn i)
    · rfl
  rcases le_or_gt t b with k|k
  · rw [ite_eq_left ⟨hi,h.le,k⟩]
    refine eqRing n hn a h (n i a) (m i a) fun v hv hv' => ?_
    have vb := hv'.trans k
    rw [e,min_eq_right hv,min_eq_left vb,max_eq_right hv,max_eq_right vb]
    have := (hn i).2.1 hv
    omega
  rw [ite_eq_right (fun he => k.not_ge he.2.2)]
  refine eqRing m hm b k (m i b) (m i a + (n i b - n i a)) fun v hv _ => ?_
  rw [e,min_eq_right (hab.trans hv),min_eq_right hv,max_eq_right hab,max_eq_left hv]
  have := (hm i).2.1 hv
  omega

end LocalPrice

end TetrominoDeposition.Sh.AnchorCylinder
