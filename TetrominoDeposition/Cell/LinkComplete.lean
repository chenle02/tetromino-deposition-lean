/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.LinkIteration
public import TetrominoDeposition.Cell.LinkStop
public import TetrominoDeposition.Cell.LinkRadius
public import TetrominoDeposition.Cell.LinkTotals
public import TetrominoDeposition.Cell.LinkTailBound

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
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma complete_link (hc : MarkedClocks α P N M) (ha : 0 < (α:ℝ))
    (hV : 1 < V) (hg : 0 < g) (hb : b+2*g = (α:ℝ))
    (hv : velocity P N (marks ∘ M) 0 ≤ g*(V-1)) (hq : 8 ≤ q)
    (ht : 1 ≤ T) (hlog : Real.log T ≤ tp T 1) (hθ : tp T (-4) ≤ 1/13)
    (hθb : 4*tp T (-4) ≤ b) (hg' : 48*tp T (-1) ≤ g)
    (hh : 2*tp T 411 ≤ tp T 420) (hk : 12*tp T 409 ≤ tp T 411)
    (h₁ : 2 ≤ tp T 420) (h₂ : 4*tp T 407 ≤ g*tp T 420)
    (h₃ : 4*tp T 416 ≤ tp T 430) (h₄ : 2*velocity P N (marks ∘ M) 0*tp T 420 ≤ tp T 430)
    (h₅ : 11*tp T 5 ≤ tp T 1000)
    (hf : LinkTail P N M V (tp T (-4)*tp T 411) (tp T 801) (T^(-20*q)))
    (hl : tp T 420 ≤ (t:ℝ)) (hs : (t:ℝ) ≤ tp T 801)
    (hx : |(x:ℝ)-y| ≤ b*t) :
    P.real (linkFailure N M (velocity P N (marks ∘ M)) V t x y (tp T 430)) ≤ T^(-10*q) := by
  let v := velocity P N (marks ∘ M)
  obtain ⟨j,hj,hlow,hup,hpre⟩ := link_stop ht hlog hθ hl hs
  have hcost := link_loss ht hj h₃ h₄
  have h₀ : 0 ≤ v 0 := by simpa [v] using alpha_floor hc ha 0
  have hξ : 0 ≤ 24*tp T (-6) := mul_nonneg (by norm_num) (tp_pos ht _).le
  refine le_trans (measureReal_mono (missed_mono N M t x y
    (sub_le_sub_left hcost (bestValue v V t ((x:ℝ)-y))))) ?_
  refine le_trans ?_ (link_total ht hj hq h₅)
  refine link_iteration hc ha hf (by positivity) hV hg hv (tp_pos ht _) hθ
    (tp_pos ht _) hξ hθb hs j (by linarith only [hb,link_slack ht hj hg'])
    (by linarith only [h₁,hlow]) ?_ (mul_le_mul_of_nonneg_right hup h₀) ?_ x y hx
  · rw [tp_mul ht]
    norm_num
    linarith only [h₂,mul_le_mul_of_nonneg_left hlow hg.le]
  intro i hi
  exact link_radius ht (hpre i hi) hθ hk hh

end Chord

end TetrominoDeposition.Cell
