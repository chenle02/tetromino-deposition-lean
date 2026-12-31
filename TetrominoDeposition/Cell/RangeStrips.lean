/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LongStrip

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {J W η ρ z₀ : ℝ}

structure RangeLaw (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (H : TailParameters)
    (v : ℝ → ℝ) (a T q : ℝ) : Prop where
  many : LongWindow P N M H v a T q
  site : ∃ C : ℝ, C ≤ tp T 1 ∧ 0 < C ∧ SiteTail P N M a C q

lemma range_strips (hc : MarkedClocks α P N M)
    (hf : RangeFrame H (velocity P N (marks ∘ M)) a b T R A r q L D h)
    (ha : RangeLaw P N M H (velocity P N (marks ∘ M)) a T q)
    (hw : rangeSlope (velocity P N (marks ∘ M)) a b L h R w)
    (hl : 1 ≤ (l:ℝ)) (hu : (l:ℝ) ≤ L) :
    let v := velocity P N (marks ∘ M)
    let e := pieceTolerance L (A*h) l
    stripBound P N M v l w (R^8*D) e (stripBudget R r q*((l:ℝ)/L)^2) := by
  intro v e t X p hp
  have ho := hf.ord
  obtain ⟨C,hC,hC',ht⟩ := ha.site
  by_cases hb : (l:ℝ) ≤ tp T 960 ∨ tp T 510 ≤ p*e
  · exact short_strip hc hf.time (by linarith only [ho.moment]) hl hu
      (hf.length.trans hf.ceiling) hf.height ho.big hp hC hC' rfl hw.1 ht hb
      hf.level hf.levelHi (zero_lt_one.trans_le ho.period) hf.period
      (mul_nonneg (by positivity) (zero_le_one.trans hf.bigD)) hf.strip t X
  obtain ⟨h₁,h₂⟩ := not_or.mp hb
  exact long_strip hf hw (le_of_not_ge h₁) hu rfl hp (le_of_not_ge h₂) ha.many t X

end Chord

end TetrominoDeposition.Cell
