/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.DisplacementMargin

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

lemma value_at_cut (ht : 1 ≤ T) (hl : tp T 712/2 ≤ (l:ℝ)) (hs : 0 < (s:ℝ))
    (hg : 0 < g) (hb : leftRate v a + g ≤ b) (hV : a+1 ≤ V)
    (hc : 114*tp T 510 ≤ g*tp T 609) (hd : 57*tp T (-45) ≤ tp T (-3))
    (hw : |w| < a) (hρ : tp T (-3) ≤ edgeDist a w)
    (he : tp T 440 ≤ e) (he' : e ≤ tp T 510)
    (hE : 0 ≤ E) (hE' : E ≤ tp T 510) (hE'' : E ≤ tp T 5*e)
    (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hmargin : ∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+g*d^2 ≤ leftRate v (a+d))
    (hx : atBudget v a w e E s x l y) :
    |(x:ℝ)-y| ≤ b*l ∧
    remainingValue v a e s x l y-2*e ≤ bestValue v V l ((x:ℝ)-y)-tp T 430 := by
  have ha := (abs_nonneg w).trans_lt hw
  have hl' : 0 < (l:ℝ) := (half_pos (tp_pos ht _)).trans_le hl
  have hp := (tp_pos ht 440).trans_le he
  have hh := tolerance_pos hp hl' hs
  unfold atBudget at hx
  obtain ⟨h₁,h₂,h₃⟩ := rates_at_cut ht hl hg hb hc hw hρ hp he' hE hE' hv hf hmargin
    (by linarith only [hx,hh] : tiltLoss v a l ((x:ℝ)-y) w ≤ E+56*e)
  have h₄ : a+tp T (-50) ≤ V := (add_le_add_right
    ((tp_mono ht (by norm_num : (-50:ℝ) ≤ 0)).trans_eq (tp_zero T)) _).trans hV
  have h₅ := excess_loss ht hρ hp hE'' hd
  have h₆ : 0 ≤ (E+56*e)/edgeDist a w := div_nonneg (by positivity) (edge_pos hw).le
  obtain ⟨_,_,_,hi⟩ := extendSlopes v hv hf a (tp T (-50)) l ((x:ℝ)-y)
    _ ha (tp_pos ht _) hl' h₆ h₁ h₃
  refine ⟨h₂,?_⟩
  unfold remainingValue
  linarith only [hh,h₅,(hi V h₄).1,(tp_mono ht (by norm_num : (430:ℝ) ≤ 440)).trans he]

end Chord

end TetrominoDeposition.Cell
