/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. The spacing
bound at the origin transfers to each deterministic centre. Adapted from Shells,
Interior.CloseShift.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofSpacing
public import TetrominoDeposition.Sh.UprightInteriorProofShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {X : AxisZ} {p q : History} {v a t y w d h δ : ℝ}

lemma close_shift (n : ℤ) (hp : ClosePair v a t y w d h X) :
    ClosePair v a t (y-n) w d h (shiftAxis n X) := by
  obtain ⟨p,q,ha,hs,hc,ha',hs',hc',hn,hd⟩ := hp
  refine ⟨shiftPath n p,shiftPath n q,(shift_across _).mpr ha,close_shift_start n hs,?_,
    (shift_across _).mpr ha',close_shift_start n hs',?_,?_,?_⟩
  · rw [Sh.Upright.cost,← History.barPay,shift_reward]
    exact hc
  · rw [Sh.Upright.cost,← History.barPay,shift_reward]
    exact hc'
  · rintro c ⟨h₁,h₂,he⟩
    rw [shift_site,shift_site,sub_left_inj] at he
    exact hn c ⟨h₁,h₂,he⟩
  · intro c h₁ h₂
    rw [shift_distance]
    exact hd c h₁ h₂

lemma close_zero_iff (n : ℤ) :
    ClosePair v a t 0 w d h (shiftAxis n X) ↔ ClosePair v a t n w d h X := by
  constructor
  · intro he
    simpa only [Int.cast_neg,sub_neg_eq_add,zero_add,shift_inverse] using close_shift (-n) he
  · intro he
    simpa only [sub_self] using close_shift n he

lemma close_at_zero {μ : Measure AxisZ} [IsProbabilityMeasure μ]
    (ht : 0 < t) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hc : SpacingTransfer μ v) (hp : SpatialLaw μ)
    (hb : ∀ E, ReadsPair (fun z => ∃ p q, Spaced v a (a+t) w d h z.1 z.2 p q) E →
      (μ.prod μ).real E ≤ δ) (n : ℤ) :
    ∃ A, Reads (ClosePair v a t n w d h) A ∧ μ.real A ≤ δ := by
  obtain ⟨A,B,ha,he,hc'⟩ := hc a (a+t) (lt_add_of_pos_right _ ht) w d h hw hh
  refine ⟨shiftAxis n ⁻¹' A,⟨ha.1.preimage (hp n).measurable,fun X hX => ?_⟩,?_⟩
  · rw [mem_preimage,ha.2 _ (shift_regular hX _),← close_zero_iff n]
    constructor
    · rintro ⟨p,q,⟨⟨h₁,h₂⟩,h₃,⟨h₄,h₅⟩,h₆,h₇⟩,h₈⟩
      exact ⟨p,q,h₁,h₃,h₂,h₄,h₆,h₅,h₈,h₇⟩
    · rintro ⟨p,q,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
      exact ⟨p,q,⟨⟨h₁,h₃⟩,h₂,⟨h₄,h₆⟩,h₅,h₈⟩,h₇⟩
  · rw [measureReal_def,(hp n).measure_preimage ha.1.nullMeasurableSet]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hc').trans (hb _ he)

end TetrominoDeposition.Shells.Interior.BarIn
