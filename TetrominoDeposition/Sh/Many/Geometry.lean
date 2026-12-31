/-
Le Chen. P:sh-chord A2, Chapter 20, prescribed sites and many terminals. Two margins replace
the even-speed argument in Cell/DisplacementMargin, EdgeMinimum and PriceAtCut.
-/
module

public import TetrominoDeposition.Sh.ManyTarget
public import TetrominoDeposition.Sh.Track.Width
public import TetrominoDeposition.Cell.PrescribedClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Many

open Graphical Cell Cell.Chord

variable {v : ℝ → ℝ} {a ν b g c w s l d X e E m T V : ℝ}

lemma flip_convex (hv : ConvexOn ℝ univ v) : ConvexOn ℝ univ (fun x => v (-x)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ p q hp hq hpq
  simpa only [smul_eq_mul,mul_neg,← neg_add] using hv.2 (mem_univ (-x)) (mem_univ (-y)) hp hq hpq

/-- Beyond a+d the objective is bounded below by its value at a+d. Up to
that point the possible loss is at most d times the slope excess. -/
lemma outside (hv : ConvexOn ℝ univ v) (hl : 0 < l) (hd : 0 < d)
    (he : 0 ≤ e) (hx : X ≤ leftRate v a*l+e) (hz : X ≤ leftRate v (a+d)*l)
    (p : ℝ) (hp : a ≤ p) :
    objective v l X a - d*e ≤ objective v l X p := by
  rcases le_total p (a+d) with h|h
  · exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (show p-a ≤ d by linarith) he) _) (edge_cost hv hl hp hx)
  have h₁ := edge_cost hv hl (show a ≤ a+d by linarith) hx
  have h₂ := edge_cost hv hl h (show X ≤ leftRate v (a+d)*l+0 by simpa)
  rw [add_sub_cancel_left] at h₁
  exact h₁.trans (by simpa using h₂)

/-- Test the actual end reached by the displacement, with the reflected
speed on the left. The result holds at every real tilt. -/
lemma both_ends (hv : ConvexOn ℝ univ v) (hm : Margin v a ν c)
    (hw : |w| < a) (hl : 0 < l) (hE : 0 < E)
    (hd : d ∈ Ioc (0:ℝ) 1) (hg : 0 < g) (hgc : g ≤ c) (hb : ν+g ≤ b)
    (he : E/edgeDist a w ≤ g*d^2*l) (hx : tiltLoss v a l X w ≤ E) :
    |X| ≤ b*l ∧ ∀ p : ℝ, bestValue v a l X - d*(E/edgeDist a w) ≤ objective v l X p := by
  have ha := (abs_nonneg w).trans_lt hw
  have ha' : -a ≤ a := by linarith
  have hf := flip_convex hv
  have h := (loss_iff hv ha).mpr hx
  have hr := upper_end hv hw hl hE (h a ⟨ha',le_rfl⟩)
  have hn : |-w| < a := by simpa
  have hleft := upper_end (X:=-X) hf hn hl hE (by
    rw [neg_neg]
    linarith only [h (-a) ⟨le_rfl,ha'⟩])
  rw [show edgeDist a (-w) = edgeDist a w by simp [edgeDist]] at hleft
  have bound (R S Y : ℝ) (hR : R ≤ ν) (hS : R+c*d^2 ≤ S)
      (hY : Y ≤ R*l+E/edgeDist a w) : Y ≤ b*l ∧ Y ≤ S*l := by
    have k := (mul_le_of_le_one_right hg.le (pow_le_one₀ hd.1.le hd.2 (n:=2)))
    have f : R+g*d^2 ≤ b := by linarith
    have f' : R+g*d^2 ≤ S := by linarith only [hS,mul_le_mul_of_nonneg_right hgc (sq_nonneg d)]
    constructor <;> linarith only [hY,he,mul_le_mul_of_nonneg_right f hl.le,
      mul_le_mul_of_nonneg_right f' hl.le]
  obtain ⟨h₁,h₂⟩ := bound _ _ _ hm.right (hm.right_grows d hd) hr
  obtain ⟨h₃,h₄⟩ := bound _ _ _ hm.left (hm.left_grows d hd) hleft
  have he' := div_nonneg hE.le (edge_pos hw).le
  refine ⟨abs_le.mpr ⟨by linarith only [h₃],h₁⟩,?_⟩
  intro p
  rcases le_total p (-a) with hp|hp
  · have hcost := outside hf hl hd.1 he' hleft h₄ (-p) (by linarith)
    have hmin := best_le hv ha l X (show -a ∈ Icc (-a) a from ⟨le_rfl,ha'⟩)
    simp only [objective,neg_neg] at hcost hmin ⊢
    linarith only [hmin,hcost]
  rcases le_total p a with hp'|hp'
  · exact (sub_le_self _ (mul_nonneg hd.1.le he')).trans (best_le hv ha l X ⟨hp,hp'⟩)
  exact (sub_le_sub (best_le hv ha l X (show a ∈ Icc (-a) a from ⟨ha',le_rfl⟩))
    le_rfl).trans (outside hv hl hd.1 he' hr h₂ p hp')

/-- Compare the restricted centred minimum with the physical minimum
used by MarkRun. The physical minimizer is tested at p−m. -/
lemma price (hv : ConvexOn ℝ univ v) (hm : Margin (centred v m) a ν c)
    (ht : 1 ≤ T) (hl : tp T 712/2 ≤ l) (hs : 0 < s)
    (hg : 0 < g) (hgc : g ≤ c) (hb : ν+g ≤ b) (hV : 1 < V)
    (hc : 114*tp T 510 ≤ g*tp T 609) (hd : 57*tp T (-45) ≤ tp T (-3))
    (hw : |w| < a) (hρ : tp T (-3) ≤ edgeDist a w)
    (he : tp T 440 ≤ e) (he' : e ≤ tp T 510)
    (hE : 0 ≤ E) (hE' : E ≤ tp T 510) (hE'' : E ≤ tp T 5*e)
    (hx : tiltLoss (centred v m) a l X w + 56*pieceTolerance s e l ≤ E+56*e) :
    |X| ≤ b*l ∧ bestValue (centred v m) a l X - 52*pieceTolerance s e l - 2*e - m*X ≤
      bestValue v V l X - tp T 430 := by
  have hl' := (half_pos (tp_pos ht 712)).trans_le hl
  have hp := (tp_pos ht 440).trans_le he
  have hh := tolerance_pos hp hl' hs
  have hδ : tp T (-50) ∈ Ioc (0:ℝ) 1 :=
    ⟨tp_pos ht _,(tp_mono ht (by norm_num : (-50:ℝ) ≤ 0)).trans_eq (tp_zero T)⟩
  obtain ⟨h₁,h₂⟩ := both_ends (Track.convex hv m) hm hw hl' (by positivity : 0 < E+56*e)
    hδ hg hgc hb (excess_rate ht hρ hl he' hE' hg hc)
    (X:=X) (by linarith only [hx,hh])
  obtain ⟨p,_,heq,_⟩ := best_point hv (by linarith : 0 < V) l X
  have h := h₂ (p-m)
  simp only [objective,centred,add_sub_cancel] at h
  refine ⟨h₁,?_⟩
  rw [heq,objective]
  linarith only [h,hh,excess_loss ht hρ hp hE'' hd,
    (tp_mono ht (by norm_num : (430:ℝ) ≤ 440)).trans he]

end TetrominoDeposition.Sh.Link.Many
