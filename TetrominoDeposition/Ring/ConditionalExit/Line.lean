/-
Le Chen. Identifying the distant visit on an ordinary line route. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalExit.Distance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Escape

open Graphical Lift Confined Box

lemma line_far (s : Time) (v b z d : ℝ) (n : Counts) (m : Cell.Bits) :
    onLine s (exitStarts z (b^2),z,d*b^2) (v*(s:ℝ) - (1/8)*d*b) n m ↔
      far 0 s v b z 1 d n m := by
  rw [line_iff]
  simp only [far,exitStarts_iff,lineRecord_iff,one_mul,NNReal.coe_zero,sub_zero]
  constructor
  · rintro ⟨x,hx,q,V,⟨y,hy⟩,hq,hl⟩
    exact ⟨x,y,q,V,hx,hy,hq,hl⟩
  · rintro ⟨x,y,q,V,hx,hy,hq,hl⟩
    exact ⟨x,hx,q,V,⟨y,hy⟩,hq,hl⟩

lemma line_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} {s : Time} {v b z d K c d₀ : ℝ}
    (hb : 0 < b) (hK : 1 ≤ K) (h₀ : 1 ≤ d₀)
    (hc : ∀ j : ℝ, d₀ ≤ j → 1 ≤ c*j ∧ 2*K*(c*j + Real.log (2+(2*j+1))) ≤ j/4)
    (hd : max d₀ 4 ≤ d)
    (hbox : ∀ R u : ℝ, 1 ≤ R → 1 ≤ u →
      P.real {ω | ¬ allSubintervals {w : ℤ | |(w:ℝ)-z| ≤ R*b^2} 0 s v (1/(2*b))
        (K*b*(u + Real.log (2+R))) (N ω) (M ω)} ≤ K * Real.exp (-u)) :
    P.real {ω | onLine s (exitStarts z (b^2),z,d*b^2)
      (v*(s:ℝ) - (1/8)*d*b) (N ω) (M ω)} ≤ (2*K)*Real.exp (-(c*d)) := by
  simp only [line_far]
  exact far_bound bot_le hb hK h₀ hc (max_le_iff.mp hd).1
    (by simpa only [mul_one] using (max_le_iff.mp hd).2) hbox

end TetrominoDeposition.Ring.Escape
