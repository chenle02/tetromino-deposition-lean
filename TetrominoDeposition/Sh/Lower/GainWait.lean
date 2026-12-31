/-
Le Chen. Transfer the box event to the enlarged schedule. The row filtering follows
Cell/IncrementPricesEarly.lean. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.SwitchGain
public import TetrominoDeposition.Cell.IncrementPricesEarly

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Lower

open Graphical
open Cell (Bits)
open Cell.Competition (boxRows fill lastRow fill_count fill_mark stamp_congr supplied_tag
  schedule keepOrdinary letters tag room_of_pair)
open Cell.IncrementPrices (pairIn)
open scoped Classical

variable {Ω : Type*} {N : Ω → Counts} {B : Ω → Bits}
  {r t Δ : Time} {y a : ℤ} {q : ℕ} {ω : Ω}

/-- The gain on the box word from the box event and the two launches. -/
lemma gain_of_wait (hd : MoveDuality) (hg : MoveGain) (hn : regular (N ω)) (hy : 1 ≤ y)
    (hx : boxRows N B q ω ∈ waitSet q y a Δ r t)
    (hp : pairIn Δ (turnTime q y a r t (boxRows N B q ω)) (lastRow N B q ω)) :
    1 ≤ MoveSearch.boxGain 1 y 0 a t q (N ω) (B ω) := by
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
  rw [← List.append_assoc] at hJ eJ
  have hcm : c ∈ Finset.Ico (-q : ℤ) (-q + ((2*q+2 : ℕ):ℤ)) := by
    rw [ec, Finset.mem_Ico]; push_cast; omega
  rw [MoveSearch.boxGain, eJ]
  change 1 ≤ MoveSearch.gain 1 _ _ _ _ _
    (((U ++ W₁) ++ p.2.1::V).map (tag c (B ω)))
  rw [List.map_append, List.map_cons, show tag c (B ω) p.2.1 =
    (some p.2.1.1,B ω p.2.1) from Prod.ext (ite_eq_left hzc') rfl]
  refine box_gain_of_room hd hg hy hz (by rw [e₁,e₂]; exact g.2.1.1)
    (by rw [e₁,e₂]; exact g.2.1.2) ?_
  refine room_of_pair hn hJ hcm hzc' (Δ:=Δ) (by rw [ec]; exact hp) ?_
  intro w hwV hwc hk
  have hk' : w.1 = turnCut y a (B ω) p ∨ w.1 = turnCut y a (B ω) p + 1 := by
    simp only [turnCut, ← e₁]; exact hk
  have hwp : w ∈ p.2.2 := by
    rw [← eV]; exact List.mem_filter.2 ⟨hwV,by simpa using hwc⟩
  by_contra hlt
  refine hw ⟨w,hwp,?_,?_⟩
  · rw [ecut]; exact hk'
  · rw [stamp_congr (fill_count hz), stamp_congr (fill_count (hV w hwp))]
    exact not_le.1 hlt

end TetrominoDeposition.Sh.Lower
