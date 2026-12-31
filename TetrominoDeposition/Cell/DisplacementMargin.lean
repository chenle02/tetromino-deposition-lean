/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.MarginExcess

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

lemma rates_at_cut {l : ℝ} (ht : 1 ≤ T) (hl : tp T 712/2 ≤ l)
    (hg : 0 < g) (hb : leftRate v a + g ≤ b)
    (hc : 114*tp T 510 ≤ g*tp T 609)
    (hw : |w| < a) (hρ : tp T (-3) ≤ edgeDist a w)
    (he : 0 < e) (he' : e ≤ tp T 510) (hE : 0 ≤ E) (hE' : E ≤ tp T 510)
    (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hmargin : ∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+g*d^2 ≤ leftRate v (a+d))
    (hx : tiltLoss v a l X w ≤ E+56*e) :
    |X| ≤ leftRate v a*l+(E+56*e)/edgeDist a w ∧ |X| ≤ b*l ∧
    |X| ≤ leftRate v (a+tp T (-50))*l := by
  have ha := (abs_nonneg w).trans_lt hw
  have hl' : 0 < l := (half_pos (tp_pos ht _)).trans_le hl
  have hd : tp T (-50) ∈ Ioc (0:ℝ) 1 :=
    ⟨tp_pos ht _,(tp_mono ht (by norm_num : (-50:ℝ) ≤ 0)).trans_eq (tp_zero T)⟩
  have hi := displacement_bound hv hf hw hl' (by positivity : 0 < E+56*e)
    ((loss_iff hv ha).mpr hx)
  have hm := excess_rate ht hρ hl he' hE' hg hc
  have hn := mul_le_mul_of_nonneg_right (hmargin _ hd) hl'.le
  have hp : tp T (-50)^2 ≤ 1 := pow_le_one₀ hd.1.le hd.2
  have hk : leftRate v a+g*tp T (-50)^2 ≤ b :=
    (add_le_add_right (mul_le_of_le_one_right hg.le hp) _).trans hb
  exact ⟨hi,by linarith only [hi,hm,mul_le_mul_of_nonneg_right hk hl'.le],
    by linarith only [hi,hm,hn]⟩

end Chord

end TetrominoDeposition.Cell
