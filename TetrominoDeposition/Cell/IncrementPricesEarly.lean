/-
Le Chen. The wait count, part 2c: at an integer price the price difference pays for an early
meeting without a short wait. Book, Chapter 15. The probability of the short waits is not
bounded here.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesEvent
public import Mathlib.Order.Filter.AtTopBot.Interval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open IncrementPrices
open scoped Classical Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {n : Counts} {b : Bits}
  {r t Δ : Time} {y a : ℤ} {q : ℕ} {ω : Ω}

omit [MeasurableSpace Ω] in
lemma fill_count {i : ℤ} (h : i ∈ Finset.Icc (-q : ℤ) q) :
    (fill (boxRows N B q ω)).1 i = N ω i := by
  simp only [fill, h, dite_true, boxRows]

omit [MeasurableSpace Ω] in
lemma fill_mark {k : Key} (h : k.1 ∈ Finset.Icc (-q : ℤ) q) :
    (fill (boxRows N B q ω)).2 k = B ω k := by
  simp only [fill, h, dite_true, boxRows]
  rfl

omit [MeasurableSpace Ω] in
/-- The gain on the box word from the box event and the two launches. -/
lemma gain_of_wait (hn : regular (N ω)) (hy : 1 ≤ y)
    (hx : boxRows N B q ω ∈ waitSet q y a Δ r t)
    (hp : pairIn Δ (turnTime q y a r t (boxRows N B q ω)) (lastRow N B q ω)) :
    1 ≤ packetGain y a t q (N ω) (B ω) := by
  obtain ⟨⟨p,ht⟩,hs⟩ := hx
  have hw : ¬ shortWait y a Δ t (fill (boxRows N B q ω)).1 (fill (boxRows N B q ω)).2 p :=
    fun h => hs ⟨p,ht,h⟩
  rw [turnTime_eq hy ht] at hp
  obtain ⟨hU,hz,hV⟩ := ht.sites
  obtain ⟨g,ecut⟩ := ht.congr (n':=N ω) (B':=B ω) (fun i hi => fill_count hi)
    (fun k hk => fill_mark hk)
  rw [stamp_congr (fill_count hz)] at hp
  obtain ⟨J,hJ,eJ⟩ := supplied_tag hn (B ω) (-q : ℤ) (2*q+2) t
  let c : ℤ := -q + ((2*q+2 : ℕ):ℤ) - 1
  have ec : c = (q:ℤ)+1 := by simp only [c]; push_cast; ring
  -- the ordinary part of the full schedule is the schedule of the box
  have hf : schedule (N ω) (Finset.Icc (-q : ℤ) q) 0 t (J.filter fun z => decide (z.1 < c)) := by
    refine ⟨fun z => ?_,hJ.2.filter _⟩
    rw [List.mem_filter, hJ.1, decide_eq_true_eq, ec, Finset.mem_Ico, Finset.mem_Icc]
    push_cast
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩; exact ⟨⟨h₁.1,by omega⟩,h₂⟩
    · rintro ⟨h₁,h₂⟩; exact ⟨⟨⟨h₁.1,by omega⟩,h₂⟩,by omega⟩
  obtain ⟨U,W,rfl,eU,eW⟩ := List.filter_eq_append_iff.1 (hf.unique g.1)
  obtain ⟨W₁,V,rfl,hW₁,hzc,eV⟩ := List.filter_eq_cons_iff.1 eW
  have hzc' : p.2.1.1 < c := of_decide_eq_true hzc
  have eW₁ : W₁.filter (fun z => decide (z.1 < c)) = [] :=
    List.filter_eq_nil_iff.2 fun z hz => hW₁ z hz
  -- tags keep exactly the ordinary letters
  have tagged : ∀ D : List Key, keepOrdinary (D.map (tag c (B ω))) =
      letters (B ω) (D.filter fun z => decide (z.1 < c)) := by
    intro D
    induction D with
    | nil => rfl
    | cons z D ih =>
      by_cases h : z.1 < c
      · rw [List.filter_cons_of_pos (by simpa using h)]
        simp only [letters, List.map_cons] at ih ⊢
        rw [← ih]
        simp only [keepOrdinary, tag, h, ite_true, List.filterMap_cons, Option.map_some]
      · rw [List.filter_cons_of_neg (by simpa using h), ← ih]
        simp only [keepOrdinary, List.map_cons, tag, h, ite_false, List.filterMap_cons,
          Option.map_none]
  have e₁ : keepOrdinary ((U ++ W₁).map (tag c (B ω))) = letters (B ω) p.1 := by
    rw [tagged, List.filter_append, eU, eW₁, List.append_nil]
  have e₂ : keepOrdinary (V.map (tag c (B ω))) = letters (B ω) p.2.2 := by rw [tagged, eV]
  have e₃ : keepOrdinary (((U ++ W₁) ++ p.2.1::V).map (tag c (B ω))) =
      letters (B ω) p.1 ++ (p.2.1.1,B ω p.2.1)::letters (B ω) p.2.2 := by
    have ec' : (p.2.1::V).filter (fun z => decide (z.1 < c)) = p.2.1::p.2.2 := by
      rw [← eV]; exact List.filter_cons_of_pos hzc
    rw [tagged, List.filter_append, List.filter_append, eU, eW₁, List.append_nil, ec',
      letters_split]
  rw [← List.append_assoc] at hJ eJ
  have hcm : c ∈ Finset.Ico (-q : ℤ) (-q + ((2*q+2 : ℕ):ℤ)) := by
    rw [ec, Finset.mem_Ico]; push_cast; omega
  have key := gain_of_pair (b:=a) hn hy hJ hcm hzc' (by rw [e₁, e₂]; exact g.2.1.1)
    (by rw [e₃]; exact g.2.1.2) (Δ:=Δ) (by rw [ec]; exact hp) (by
      intro k w hwV hwc hk
      have hk' : w.1 = turnCut y a (B ω) p ∨ w.1 = turnCut y a (B ω) p + 1 := by
        simp only [turnCut, ← e₁]; exact hk
      have hwp : w ∈ p.2.2 := by
        rw [← eV]; exact List.mem_filter.2 ⟨hwV,by simpa using hwc⟩
      by_contra hlt
      refine hw ⟨w,hwp,?_,?_⟩
      · rw [ecut]; exact hk'
      · rw [stamp_congr (fill_count hz), stamp_congr (fill_count (hV w hwp))]
        exact not_le.1 hlt)
  rw [← eJ] at key
  exact key

/-- An early meeting at a tie of price a is read by every large box. -/
lemma turn_in_boxes (hn : good n) (hy : 1 ≤ y) (hr : r ≤ t) {R : Bits}
    (he : ancestor 0 r t ((n,b),R) 0 = ancestor 0 r t ((n,b),R) y)
    (ha : lineScore n (marks b) 0 (initialWindow t) .output 0 -
      lineScore n (marks b) y (initialWindow t) .output 0 = a) :
    ∀ᶠ q : ℕ in atTop, ∃ p, isTurn (Finset.Icc (-q : ℤ) q) y a r t n b p := by
  have hq : Tendsto (fun q : ℕ => Finset.Icc (-q : ℤ) q) atTop atTop := Finset.tendsto_Icc_neg
  filter_upwards [hq.eventually (turn_of_meeting hn hy hr he),
    hq.eventually (eventually_flow hn (bot_le : (0:Time) ≤ t) 0),
    hq.eventually (eventually_flow hn (bot_le : (0:Time) ≤ t) y)] with q h h₀ h₁
  obtain ⟨J,hJ,_⟩ := schedule_exists hn.1 r t (Finset.Icc (-q : ℤ) q)
  obtain ⟨K,hK,_⟩ := schedule_exists hn.1 0 r (Finset.Icc (-q : ℤ) q)
  obtain ⟨C,z',D,e,ht⟩ := h J K hJ hK
  obtain ⟨U,W,rfl,eU,eW⟩ := List.map_eq_append_iff.1 e
  obtain ⟨z,V,rfl,ez,eV⟩ := List.map_eq_cons_iff.1 eW
  have hs := schedule_join hn.1 hr hJ hK
  rw [List.append_assoc, List.cons_append] at hs
  have el : letters b (V ++ K) = D ++ letters b K := by
    rw [letters, List.map_append]; exact congrArg (· ++ _) eV
  refine ⟨(U,z,V ++ K),hs,⟨?_,?_⟩,(hJ.valid hn.1 (List.mem_append_right _ List.mem_cons_self)).1.1⟩
  · change turns y 0 (letters b U) (z.1,b z) (letters b (V ++ K))
    rw [el, show letters b U = C from eU, show (z.1,b z) = z' from ez]
    exact ht
  · change tied y a (letters b U ++ (z.1,b z)::letters b (V ++ K))
    rw [← letters_split b (U,z,V ++ K), tied, hs.flow_eq hn b]
    have g₀ := affine_height hn (marks b) t 0 0
    have g₁ := affine_height hn (marks b) t y 0
    rw [zero_mul, sub_zero] at g₀ g₁
    have k₀ := (h₀ b fun j => 0*(j:ℝ)).symm.trans g₀
    have k₁ := (h₁ b fun j => 0*(j:ℝ)).symm.trans g₁
    refine k₀.trans ((?_ : _ = _).trans (congrArg (· + (a:ℝ)) k₁).symm)
    linarith

/-- Part 2 of the wait count. On the event of an early meeting at price a for
which, in all large boxes, no ordinary launch follows the change of colour
within Δ at the two boundary sites, the price difference pays
α exp(-Δ) Δ²/2 times the probability. -/
theorem pay_wait (h : MarkedClocks α P N B) (hy : 1 ≤ y) (hr : r ≤ t) (hΔ : Δ ≤ r) (a : ℤ)
    (R : Bits) :
    pairRate α Δ * P.real {ω | ancestor 0 r t ((N ω,B ω),R) 0 = ancestor 0 r t ((N ω,B ω),R) y ∧
        diffScore N B t y 0 ω = a ∧
        ∀ᶠ q : ℕ in atTop, boxRows N B q ω ∉ shortSet q y a Δ r t} ≤
      hinge P N B t (y+1) 0 a - hinge P N B t y 0 a := by
  have hg := (depth_and_good h.1).2
  refine pay_pair (A:=fun q => waitSet q y a Δ r t) (S:=fun q => turnTime q y a r t) h t hy a
    (fun q => waitSet_meas q y a Δ r t) (fun q => turnTime_meas hy q a r t)
    (fun q x hx => hΔ.trans (turnTime_late hy hx.1).le) (fun q => ?_) ?_
  · filter_upwards [hg] with ω hω hx hp
    exact gain_of_wait hω.1 hy hx hp
  · filter_upwards [hg] with ω hω hF
    obtain ⟨he,ha,hs⟩ := hF
    filter_upwards [turn_in_boxes hω hy hr he ha, hs] with q hq hsq
    obtain ⟨p,hp⟩ := hq
    exact ⟨⟨p,(hp.congr (fun i hi => (fill_count hi).symm) fun k hk => (fill_mark hk).symm).1⟩,hsq⟩

end Competition

end TetrominoDeposition.Cell
