/- Le Chen. Square A4, law of the patched clocks. -/
module

public import TetrominoDeposition.Sh.AnchorTestCount.Splice
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorTestCount

open Graphical
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : Counts} {J : Set ℤ} {a b : Time} {Q : Refill.Box}

open Cell Cell.Competition Cell.BoxRedraw

lemma patch_eq (J : Set ℤ) (hab : a ≤ b) (hm : regular m) (hn : regular n)
    (hq : ∀ i, ¬ring m i a) :
    patch J a b m n = countsOf (redraw J a b (fieldOf m allSticky) (fieldOf n allSticky)) := by
  let x := fieldOf m allSticky
  let y := fieldOf n allSticky
  have hx := field_sites hm allSticky
  have hy := field_sites hn allSticky
  funext i t
  have ex (s : Time) : m i s = x (i,true) s + x (i,false) s :=
    congrFun (congrFun (countsOf_field hm allSticky).symm i) s
  have ey (s : Time) : n i s = y (i,true) s + y (i,false) s :=
    congrFun (congrFun (countsOf_field hn allSticky).symm i) s
  unfold patch countsOf
  by_cases hi : i ∈ J
  · have e : (if t < a then m i t else past a m i) = m i (min t a) := by
      rw [past_eq hm i (hq i)]
      split
      · rw [min_eq_left (by order)]
      · rw [min_eq_right (by order)]
    rw [ite_eq_left hi, e, redraw_on hab (hx (i,true)).1 hi, redraw_on hab (hx (i,false)).1 hi,
      ex (min t a), ey (max a (min t b)), ey a, ex (max t b), ex b]
    have hp (e : Bool) : x (i,e) b ≤ x (i,e) (max t b) := (hx _).2.1 (le_max_right _ _)
    have hq' (e : Bool) : y (i,e) a ≤ y (i,e) (max a (min t b)) := (hy _).2.1 (le_max_left _ _)
    have := hp true
    have := hp false
    have := hq' true
    have := hq' false
    dsimp [x,y] at *
    omega
  rw [ite_eq_right hi, redraw_off (hx (i,true)).1 hi, redraw_off (hx (i,false)).1 hi]
  exact ex t

lemma patch_filled (hw : Window Q J a b) (hab : a ≤ b)
    (hm : regular m) (hn : regular n) (qm : ∀ i, ¬ring m i a) (qn : ∀ i, ¬ring n i a)
    (hg : good (patch J a b m n)) : Q.Filled m n (patch J a b m n) := by
  refine ⟨hg,fun i t => ?_⟩
  by_cases ht : 0 < t
  swap
  · split <;> simp [ring,ht]
  let p := patch J a b m n
  have eqRing (z : Counts) (hz : regular z) (l : Time) (hl : l < t) (c d : ℕ)
      (he : ∀ v, l ≤ v → v ≤ t → p i v + c = d + z i v) : ring p i t ↔ ring z i t := by
    have hs := Slab.left_shift (hg.1 i).2.1 (hz i).2.1 hl (c := c) (d := d)
      (fun v hv hvt => he v hv hvt.le)
    have h := he t hl.le le_rfl
    change leftLim (p i) t + c = d + leftLim (z i) t at hs
    simp only [ring,ht,true_and]
    omega
  change ring p i t ↔ if AnchorTestCount.region Q i t then _ else _
  rw [hw i t ht]
  by_cases hi : i ∈ J
  swap
  · simp only [hi,false_and,ite_false]
    exact eqRing m hm 0 ht 0 0 fun v _ _ => by simp [p,patch,hi]
  have e (v : Time) : p i v = m i (min v a) +
      (n i (max a (min v b)) - n i a) + (m i (max v b) - m i b) := by
    simp only [p,patch,ite_eq_left hi,past_eq hm i (qm i)]
    split
    · rw [min_eq_left (show v ≤ a by order)]
    · rw [min_eq_right (show a ≤ v by order)]
  rcases le_or_gt t a with h|h
  · have hh := eqRing m hm 0 ht 0 0 fun v _ hv => by
      have va := hv.trans h
      simp [e, min_eq_left va, min_eq_left (va.trans hab), max_eq_left va,
        max_eq_right (va.trans hab)]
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
    rw [e, min_eq_right hv, min_eq_left vb, max_eq_right hv, max_eq_right vb]
    have := (hn i).2.1 hv
    omega
  rw [ite_eq_right (fun he => k.not_ge he.2.2)]
  refine eqRing m hm b k (m i b) (m i a + (n i b - n i a)) fun v hv _ => ?_
  rw [e, min_eq_right (hab.trans hv), min_eq_right hv, max_eq_right hab, max_eq_left hv]
  have := (hm i).2.1 hv
  omega

def replaceClocks (N : Ω → Counts) (J : Set ℤ) (a b : Time) (w : Ω × Ω) :=
  patch J a b (N w.1) (N w.2)

omit [IsProbabilityMeasure P] in
lemma replace_meas (hc : Clocks P N) (J : Set ℤ) (a b : Time) :
    Measurable (replaceClocks N J a b) :=
  (patch_meas J a b).comp ((hc.1.comp measurable_fst).prodMk (hc.1.comp measurable_snd))

lemma patch_law (hc : Clocks P N) (hw : Window Q J a b) (hab : a ≤ b) :
    (P.prod P).map (replaceClocks N J a b) = P.map N ∧
    ∀ᵐ w ∂P.prod P, Q.Filled (N w.1) (N w.2) (replaceClocks N J a b w) := by
  have h := Mix.plain_clocks hc
  let X := clocksOf N (fun _ => allSticky)
  let Y := fun w : Ω × Ω => redraw J a b (X w.1) (X w.2)
  have mx := clocks_meas h
  have my : Measurable Y := (redraw_meas J a b).comp
    ((mx.comp measurable_fst).prodMk (mx.comp measurable_snd))
  have r : ∀ᵐ ω ∂P, regular (N ω) ∧ ∀ i, ¬ring (N ω) i a :=
    (regular_ae hc).and (ae_all_iff.mpr fun i => quiet_at hc i a)
  have p₁ := Measure.quasiMeasurePreserving_fst (ν := P) |>.ae r
  have p₂ := Measure.quasiMeasurePreserving_snd (μ := P) |>.ae r
  have eq : replaceClocks N J a b =ᵐ[P.prod P] countsOf ∘ Y := by
    filter_upwards [p₁,p₂] with w h₁ h₂
    exact patch_eq J hab h₁.1 h₂.1 h₁.2
  constructor
  · rw [Measure.map_congr eq, ← Measure.map_map countsOf_meas my, show
      (P.prod P).map Y = P.map X from redraw_law h J hab, Measure.map_map countsOf_meas mx]
    apply Measure.map_congr
    filter_upwards [r] with w hw'
    exact countsOf_field hw'.1 allSticky
  filter_upwards [p₁,p₂,eq,Slab.redraw_real h J hab a] with w h₁ h₂ he hr
  refine patch_filled hw hab h₁.1 h₂.1 h₁.2 h₂.2 ?_
  obtain ⟨x,B,hx,_,(he' : Y w = fieldOf x B)⟩ := hr
  change good (replaceClocks N J a b w)
  rwa [he,comp_apply,he',countsOf_field hx.1]

end TetrominoDeposition.Sh.AnchorTestCount
