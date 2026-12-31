/-
Le Chen. I4a, following SQ1 Q4. The flat path test and quarter slope, Chapter 20. Adapted
from Sh/Scales/FlatPathTest.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TestInterface
public import TetrominoDeposition.Graphical.Inputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical Cell

universe u

open Ages.Diagram (crossBudget crossSum crossSum_pos chainCost_decay tailMomentConstant
  tailMomentConstant_pos)

/-- Q4b. The height and slope may be arbitrary test scales. -/
theorem flatPathTest : FlatPathTest.{u} := by
  intro h g L ν hm
  obtain ⟨δ,hδ,N,hN,_,hs,hcost⟩ :=
    crossBudget (show 0 < 3/2 * crossSum 1 from mul_pos (by norm_num) (crossSum_pos one_pos))
  obtain ⟨A,hA,hexp,hpre⟩ := Path.Diagram.low_prefix_choice.{u}
  obtain ⟨D,hD,hdec⟩ := chainCost_decay
  have hn : 10 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' : 1 ≤ (N:ℝ) := by linarith
  have hn₀ := zero_lt_one.trans_le hn'
  have ha : 0 < A := by linarith
  have hM := tailMomentConstant_pos 1 1
  have he : δ^2 ∈ Ioo (0:ℝ) 1 := ⟨pow_pos hδ.1 _,pow_lt_one₀ hδ.1.le hδ.2 (by decide)⟩
  refine ⟨δ^2,tailMomentConstant 1 1 * ((D+2)*N),Real.exp 6,(2*A*N)⁻¹,he,
    by positivity,Real.exp_pos _,by positivity,?_⟩
  intro r hr H hH l hl ht
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast zero_lt_one.trans_le hr
  have hH₀ := zero_lt_one.trans_le hH
  have hB := mul_pos hn₀ hH₀
  have estimates {S : Type u} [MeasurableSpace S] (X : Path.Diagram S) :
      X.Tails (2*A*N)⁻¹ (Real.exp 6) 0 r l H 0 ∧
      (r:ℝ) * (g (l/4) - g 0) ≤ tailMomentConstant 1 1 * ((D+2)*N) * H := by
    have eq : X.speed = g := (hm.laws S X.law X.N X.clocks).1
    have hk : X.KernelInput := ⟨h.1.1.2 S X.law X.N X.clocks⟩
    have ht' := X.tests_in h (r := r) (η := δ^2) (l := l) (by rwa [eq])
    have hb := Path.Diagram.box_estimate h hk ht' hr₀.le hl hH hδ hN hs hcost
    have hd := Path.Diagram.low_bound h hk ht' hH₀ hl.1 (le_mul_of_one_le_left hH₀.le hn')
      hb hA hexp (hpre X hk hl.1 hB hb)
    refine ⟨Path.Diagram.tail_units h hk hH₀ hl.1 (by linarith only [hA]) hn' hb hd,?_⟩
    rw [← eq]
    exact (Path.Diagram.quarter_bound h hk hb hr₀ hl.1 hB hD hdec).trans_eq (by ring)
  constructor
  · intro S ms Q hq M hM' z hz
    let X : Path.Diagram S := ⟨Q,hq,M,hM'⟩
    have eq : X.speed = g := (hm.laws S Q M hM').1
    rw [← eq]
    exact X.tails_out h hH₀ hl.1 (estimates X).1 z hz
  obtain ⟨S,ms,Q,hq,M,_,hM'⟩ := inputs_exist.{u} (Measure.dirac ((10,false) : Mark))
  exact (estimates (S := S) ⟨Q,hq,M,hM'.1⟩).2

end TetrominoDeposition.Sh.UprightScales
