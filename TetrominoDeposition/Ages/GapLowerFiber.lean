/-
Le Chen. Testing both signs with the clocks held fixed. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapTest
public import TetrominoDeposition.Ages.GapProduct
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

def richEvent (n : ℕ) (A ε : ℝ) (pos : Bool) : Set Ω :=
  {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ A*Y.W n ∧ |(y:ℝ)| ≤ A*Y.W n ∧
    (if pos then y ≤ x else x ≤ y) ∧ ∃ q, X.HasScore 0 (Y.time n) 0 x y ω q ∧
      Y.time n*X.speed 0-ε*Y.B n ≤ q}

def lowTest (n : ℕ) (A ε : ℝ) : Set (Profile ℝ × Ω) :=
  {z | Y.gain n z < -(4*ε*Y.B n)} \ Y.testBad n A ε (ε/A)

lemma gain_measurable (n : ℕ) : Measurable (Y.gain n) :=
  ((X.evolve_joint _ 0).sub ((measurable_pi_apply 0).comp measurable_fst)).sub_const _

lemma lowTest_measurable (n : ℕ) (A ε : ℝ) : MeasurableSet (Y.lowTest n A ε) :=
  (measurableSet_lt (Y.gain_measurable n) measurable_const).diff (Y.testBad_measurable _ _ _ _)

include G in
lemma low_fiber {ω : Ω} (hn : good (X.N ω)) (hd : Cell.exactDepth (X.N ω))
    (hA : 1 ≤ A) (hp : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ν.real {P | ε*Y.B n < |Y.dev n P i|} ≤ ε)
    (he : ω ∈ Y.richEvent n A ε true ∩ Y.richEvent n A ε false) :
    ν.real {P | (P,ω) ∈ Y.lowTest n A ε} ≤ 2*ε := by
  have hν := G.limit.1
  obtain ⟨⟨x,y,hx,hy,hxy,q,hq,hq'⟩,⟨u,v,hu,hv,huv,r,hr,hr'⟩⟩ := he
  rw [two_mul]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add (hp x hx) (hp u hu)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [G.limit.2.1] with P hP h
  obtain ⟨hl,hb⟩ := h
  have ho : Y.out n (P,ω) ∉ Y.high n A ε := fun h => hb (Or.inl h)
  have hs : |Y.S n (Y.out n (P,ω)) - Y.S n P| ≤ ε/A :=
    le_of_not_gt fun h => hb (Or.inr h)
  have heA := (div_mul_cancel₀ ε (zero_lt_one.trans_le hA).ne').le
  change Y.gain n (P,ω) < -(4*ε*Y.B n) at hl
  rcases le_total 0 (Y.S n P) with hS | hS
  · left
    change ε*Y.B n < |Y.dev n P x|
    refine lt_of_not_ge fun hi => ?_
    have htest := Y.path_test G n hn hd hP hq hy hi ho hs heA
    have hz := mul_nonneg (mul_nonneg hS (sub_nonneg.mpr
      (Int.cast_le.mpr (show y ≤ x from hxy) : (y:ℝ) ≤ x))) (G.H_pos (Y.one n)).le
    linarith only [htest,hz,hq',hl]
  · right
    change ε*Y.B n < |Y.dev n P u|
    refine lt_of_not_ge fun hi => ?_
    have htest := Y.path_test G n hn hd hP hr hv hi ho hs heA
    have hz := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hS (sub_nonpos.mpr
      (Int.cast_le.mpr (show u ≤ v from huv) : (u:ℝ) ≤ v))) (G.H_pos (Y.one n)).le
    linarith only [htest,hz,hr',hl]

end GapRow

end Diagram

end TetrominoDeposition.Ages
