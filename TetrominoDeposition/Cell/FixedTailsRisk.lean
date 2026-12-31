/-
Le Chen. First tails and fixed scale estimates on the line. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTailsEvent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedTails

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
  {t s : Time} {v h K z c C : ℝ}

lemma high_bound (hm : MarkedClocks α P N M) (hs : s ≤ t)
    (hh : 0 < h) (y : ℤ) {R : ℝ}
    (he : P.real (testExcess N M v t h K z y y) ≤ R) :
    P.real (sampleScores N (marks ∘ M) ⁻¹' high s y h (z*K + (s:ℝ)*v)) ≤ R := by
  let a := t-s
  have ha : a+s = t := tsub_add_cancel_of_le hs
  have hd := (field_split (cell_inputs hm) a).2
  have eq := congrArg ENNReal.toReal (hd.measure_mem_eq (high_meas s y h (z*K + (s:ℝ)*v)))
  refine eq.symm.trans_le ((real_event_le ?_).trans he)
  filter_upwards [search_event hm.1] with ω hω hE
  exact ha ▸ high_to_excess (N:=N) (M:=M) hω.1 a s y v K z hh hE

lemma risk_bound (hm : MarkedClocks α P N M) (hh : 0 < h) (hw : 0 ≤ z*K) (y : ℤ)
    {R : ℝ} (he : P.real (sampleScores N (marks ∘ M) ⁻¹'
      high s y h (z*K + (s:ℝ)*v)) ≤ R)
    (hl : P.real {ω | z*K < (s:ℝ)*v - scoreFromZero N (marks ∘ M) .output 0 y s ω} ≤ R) :
    flatRisk P N M v s y (4*(z*K)) (4*(z*K)/h) ≤ 4*R := by
  let E := sampleScores N (marks ∘ M) ⁻¹' high s y h (z*K + (s:ℝ)*v)
  let L := {ω | z*K < (s:ℝ)*v - scoreFromZero N (marks ∘ M) .output 0 y s ω}
  have hu : P.real (E ∪ L) ≤ R+R := (measureReal_union_le _ _).trans (add_le_add he hl)
  have hb : ∀ᵐ ω ∂P, ω ∉ E ∪ L →
      |height (N ω) (M ω) s y 0 - (s:ℝ)*v| ≤ 4*(z*K) ∧
      ¬missed .start y (4*(z*K)/h) (N ω) (M ω) s 0 := by
    filter_upwards [search_event hm.1] with ω hω hgood
    have hlow := le_of_not_gt (show ¬ z*K < (s:ℝ)*v -
        scoreFromZero N (marks ∘ M) .output 0 y s ω from fun e => hgood (.inr e))
    have hid : scoreFromZero N (marks ∘ M) .output 0 y s ω = height (N ω) (M ω) s y 0 :=
      flat_window hω.1 (marks (M ω)) (initialWindow s) y
    rw [hid] at hlow
    have bound (p : Trail) (hp : p ∈ routes (N ω) (marks (M ω)) 0 s y) :
        (p.2.2:ℝ) + h/2 * distance p.2.1 y ≤ z*K + (s:ℝ)*v :=
      le_of_not_gt fun e => hgood (.inl (high_of_route hω.1 hp e))
    constructor
    · obtain ⟨p,hp,hp'⟩ := flat_attain hω.1 (M ω) s y
      have hn := mul_nonneg (half_pos hh).le (abs_nonneg ((p.2.1:ℝ) - y))
      change 0 ≤ h/2 * distance p.2.1 y at hn
      exact abs_le.mpr ⟨by linarith only [hlow,hw],by linarith only [bound p hp,hp',hn,hw]⟩
    · rintro ⟨p,hp,hp',hex⟩
      change (0:ℝ) + (p.2.2:ℝ) = height (N ω) (M ω) s y 0 at hp'
      apply hex
      change distance p.2.1 y ≤ _
      apply (le_div_iff₀ hh).mpr
      linarith only [bound p hp,hp',hlow]
  unfold flatRisk
  refine (add_le_add ((real_event_le ?_).trans hu) ((real_event_le ?_).trans hu)).trans_eq (by ring)
  · filter_upwards [hb] with ω hω h₁
    exact Classical.byContradiction fun hn => (not_lt_of_ge (hω hn).1) h₁
  · filter_upwards [hb] with ω hω h₂
    exact Classical.byContradiction fun hn => (hω hn).2 h₂

end FixedTails

end TetrominoDeposition.Cell
