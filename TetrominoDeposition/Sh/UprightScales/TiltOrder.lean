/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Profile order and the two losses in Chapter
20. Adapted from Sh/Scales/TiltOrder.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.Ordered
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

variable {n : Counts} {b : Cell.Bits} {s t : Time} {ρ f q : ℝ} {i j x y : ℤ}

lemma run_difference (ρ : ℝ) (b : Cell.Bits) (hn : good n) (hst : s ≤ t)
    {F G : Profile ℝ} (h : Monotone (fun k => F k - G k)) :
    Monotone (fun k => run ρ n b s F t k - run ρ n b s G t k) := by
  intro i j hij
  obtain ⟨x,a,ha,ea⟩ := (run_best ρ b hn hst F i).2
  obtain ⟨y,d,hd,ed⟩ := (run_best ρ b hn hst G j).2
  have left := (run_best ρ b hn hst G i).1
  have right := (run_best ρ b hn hst F j).1
  change run ρ n b s F t i - run ρ n b s G t i ≤ run ρ n b s F t j - run ρ n b s G t j
  rcases le_total x y with hxy | hyx
  · have h' : F x - G x ≤ F y - G y := h hxy
    linarith only [ea,ed,left x a ha,right y d hd,h']
  · obtain ⟨c,e,hc,he,hs⟩ := exchange_best hn hst hij hyx ha hd
    linarith only [ea,ed,left y c hc,right x e he,hs]

/-- A winning start for the tilted input can be kept at the cost of
the initial profile difference between that start and a flat winner. -/
lemma winner_loss (hn : good n) (hst : s ≤ t) {F : Profile ℝ}
    (hx : best ρ n b s t x i = ↑f) (hz : best ρ n b s t y i = ↑q)
    (win : run ρ n b s F t i = F x + f) (flat : run ρ n b s 0 t i = q) :
    0 ≤ q - f ∧ q - f ≤ F x - F y := by
  have h := (run_best ρ b hn hst 0 i).1 x f hx
  simp only [Pi.zero_apply,zero_add] at h
  constructor
  · linarith only [flat,h]
  · linarith only [win,(run_best ρ b hn hst F i).1 y q hz]

/-- When the chosen starts cross, the flat winner at the other output
is feasible here. Its loss is at most the change of the two outputs'
tilted-minus-flat difference. Both orders of the output sites are allowed. -/
lemma crossing_loss (hn : good n) (hst : s ≤ t) {F : Profile ℝ}
    (cross : (i ≤ j ∧ y ≤ x) ∨ (j ≤ i ∧ x ≤ y))
    (hx : best ρ n b s t x i = ↑f) (hy : best ρ n b s t y j = ↑q)
    (win : run ρ n b s F t i = F x + f) (flat : run ρ n b s 0 t j = q) :
    ∃ c : ℝ, best ρ n b s t y i = ↑c ∧
      run ρ n b s 0 t i - c ≤ (run ρ n b s F t j - run ρ n b s 0 t j) -
        (run ρ n b s F t i - run ρ n b s 0 t i) := by
  have swap : ∃ c e : ℝ, best ρ n b s t y i = ↑c ∧
      best ρ n b s t x j = ↑e ∧ f + q ≤ c + e := by
    rcases cross with ⟨hij,hyx⟩ | ⟨hji,hxy⟩
    · exact exchange_best hn hst hij hyx hx hy
    · obtain ⟨e,c,he,hc,h⟩ := exchange_best hn hst hji hxy hy hx
      exact ⟨c,e,hc,he,by linarith only [h]⟩
  obtain ⟨c,e,hc,he,hs⟩ := swap
  refine ⟨c,hc,?_⟩
  linarith only [win,flat,hs,(run_best ρ b hn hst F j).1 x e he]

end TetrominoDeposition.Sh.UprightScales
