/-
Le Chen. The strict distant-visit bound on the line and on the ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalExit.Line
public import TetrominoDeposition.Ring.ConditionalBox.Closure
public import TetrominoDeposition.Ring.Lift.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical Lift Box Escape

/-- The line comparison uses the same starts, distance and raw threshold.
It permits repeated residues of the starting lifts at every width. -/
theorem conditionalExit.{u} : ConditionalExit.{u} := by
  refine ⟨exitStarts_iff,?_⟩
  intro α ha
  obtain ⟨exist,box⟩ := conditionalBox.{u}.2 α ha
  refine ⟨exist,?_⟩
  intro B t₀ a R A c hr hA hc
  obtain ⟨K,hK,hbox⟩ := box B t₀ a R A c hr hA hc
  obtain ⟨r,d₀,hpos,h₀,hcharge⟩ := parameters hK
  refine ⟨1/8,r,2*K,max d₀ 4,by norm_num,hpos,by positivity,h₀.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N M hm v hp s ht z d hd b test h F
  have hb : 0 < b := hr.2.2.2.1 _ ht
  have hdist : 0 ≤ d*b^2 :=
    mul_nonneg (zero_le_one.trans (h₀.trans (max_le_iff.mp hd).1)) (sq_nonneg _)
  have lift (L : ℕ) [NeZero L] (hL : 3 ≤ L) :=
    (comparison.{u} α ha).2 Ω P N M hm L hL (exitStarts z (b^2)) s
      (-(1/8)*d*b) z (d*b^2) hdist
  have raw : -(1/8)*d*b + Cell.velocity P N (Cell.marks ∘ M) 0 * (s:ℝ) = h := by
    change -(1/8)*d*b + v * (s:ℝ) = v * (s:ℝ) - (1/8)*d*b
    rw [neg_mul,neg_mul,add_comm,sub_eq_add_neg]
  have hline := (lift 3 le_rfl).2.1
  rw [raw] at hline
  refine ⟨hline,?_,?_⟩
  · apply line_tail hb hK h₀ hcharge hd
    intro D u hD hu
    have hl : t₀ ≤ (s:ℝ) - ((0:Time):ℝ) := by simpa using ht
    have htest := (hbox Ω P N M hm hp 0 s bot_le hl z D u hD hu).2
    simpa only [NNReal.coe_zero,sub_zero] using htest
  · intro L _ hL G
    obtain ⟨hmeas,_,_,_,hcmp⟩ := lift L hL
    have hg := hmeas 0
    rw [raw] at hcmp hg
    refine ⟨?_,ENNReal.toReal_mono (measure_ne_top P _) hcmp⟩
    simpa only [pow_zero,one_mul] using hg

end TetrominoDeposition.Ring
