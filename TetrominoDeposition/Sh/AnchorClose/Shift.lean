/- Le Chen. V.3. Translate the start window without changing the number of decisions. Book,
Chapters 16 and 20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Compare
public import TetrominoDeposition.Shells.Interior.CloseShift

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

def DisjointPair (v a t y w d h : ℝ) (X : AxisZ) : Prop :=
  ∃ p q : History, slab a t X p ∧ p.start ∈ siteWindow y w ∧ Refill.cost v p ≤ d ∧
    slab a t X q ∧ q.start ∈ siteWindow y w ∧ Refill.cost v q ≤ d ∧
    p.Apart q none ∧ p.Close q none h

variable {X : AxisZ} {p q : History} {v a t y w d h δ : ℝ}

lemma shift_pair (n : ℤ) (hp : DisjointPair v a t y w d h X) :
    DisjointPair v a t (y-n) w d h (shiftAxis n X) := by
  obtain ⟨p,q,ha,hs,hc,ha',hs',hc',hn,hd⟩ := hp
  refine ⟨shiftPath n p,shiftPath n q,(shift_across _).mpr ha,Interior.close_shift_start n hs,?_,
    (shift_across _).mpr ha',Interior.close_shift_start n hs',?_,?_,?_⟩
  · simp only [Refill.cost,Anchor.pay,shiftPath,List.length_map]
    exact hc
  · simp only [Refill.cost,Anchor.pay,shiftPath,List.length_map]
    exact hc'
  · rintro c ⟨h₁,h₂,he⟩
    rw [shift_site,shift_site,sub_left_inj] at he
    exact hn c ⟨h₁,h₂,he⟩
  · intro c h₁ h₂
    rw [shift_distance]
    exact hd c h₁ h₂

lemma shift_to_zero (n : ℤ) :
    DisjointPair v a t 0 w d h (shiftAxis n X) ↔ DisjointPair v a t n w d h X := by
  constructor
  · intro he
    simpa only [Int.cast_neg,sub_neg_eq_add,zero_add,shift_inverse] using shift_pair (-n) he
  · intro he
    simpa only [sub_self] using shift_pair n he

lemma at_centre {μ : Measure AxisZ} [IsProbabilityMeasure μ]
    (ht : 0 < t) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hc : ComparePairs μ v) (hp : SpatialLaw μ)
    (hb : ∀ E, ReadsPair (fun z => ∃ p q, SpacedPair v a (a+t) w d h z.1 z.2 p q) E →
      (μ.prod μ).real E ≤ δ) (n : ℤ) :
    ∃ A, Reads (DisjointPair v a t n w d h) A ∧ μ.real A ≤ δ := by
  obtain ⟨A,B,ha,he,hc'⟩ := hc a (a+t) (lt_add_of_pos_right _ ht) w d h hw hh
  refine ⟨shiftAxis n ⁻¹' A,⟨ha.1.preimage (hp n).measurable,fun X hX => ?_⟩,?_⟩
  · rw [mem_preimage,ha.2 _ (shift_regular hX _),← shift_to_zero n]
    constructor
    · rintro ⟨p,q,⟨⟨h₁,h₂⟩,h₃,⟨h₄,h₅⟩,h₆,h₇⟩,h₈⟩
      exact ⟨p,q,h₁,h₃,h₂,h₄,h₆,h₅,h₈,h₇⟩
    · rintro ⟨p,q,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
      exact ⟨p,q,⟨⟨h₁,h₃⟩,h₂,⟨h₄,h₆⟩,h₅,h₈⟩,h₇⟩
  · rw [measureReal_def,(hp n).measure_preimage ha.1.nullMeasurableSet]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hc').trans (hb _ he)

end TetrominoDeposition.Sh.SquareClose
