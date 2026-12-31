/-
Le Chen. P:sh-chord A2, Chapter 20. General marks. Adapted from Cell/LinkRadius, LinkTotals,
LinkComplete and VelocityRunClosure.
-/
module

public import TetrominoDeposition.Sh.Run.Iteration
public import TetrominoDeposition.Sh.Run.Tail
public import TetrominoDeposition.Cell.SpeedTilt

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Run

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C K L : ℝ}

lemma radius (ht : 1 ≤ T) (hl : tp T 420 ≤ X)
    (hu : tp T (-4) ≤ 1/13) (hg : 12*K*tp T 409 ≤ tp T 411)
    (hh : 2*tp T 411 ≤ tp T 420) :
    2*tp T 411 ≤ X ∧ 1 ≤ tp T (-4)*X ∧
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 12*K*tp T (-4)*X*r ≤ tp T 411 ∧
      12*tp T (-4)*tp T 411/r ≤ 24*tp T (-6)*((1-tp T (-4))*X) := by
  have hp := tp_pos ht (-4)
  have hx := (tp_pos ht 420).trans_le hl
  have hr := tp_pos ht 413
  refine ⟨hh.trans hl,?_,tp T 413/X,div_pos hr hx,div_le_one_of_le₀
    ((tp_mono ht (by norm_num : (413:ℝ) ≤ 420)).trans hl) hx.le,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hp.le)
    rw [tp_mul ht]
    exact one_le_tp ht (by norm_num)
  · rw [mul_assoc, mul_div_cancel₀ _ hx.ne',mul_assoc,tp_mul ht]
    norm_num
    exact hg
  rw [div_le_iff₀ (div_pos hr hx),mul_assoc (24*_) _ _,mul_assoc (1-_) _ _,
    mul_div_cancel₀ _ hx.ne']
  have hh' : 12*tp T (-4)*tp T 411 = 24*tp T (-6)*((1/2)*tp T 413) := by
    rw [mul_assoc 12,tp_mul ht,show 24*tp T (-6)*(1/2*tp T 413) =
      12*(tp T (-6)*tp T 413) by ring,tp_mul ht]
    norm_num
  rw [hh']
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith) hr.le)
    (mul_nonneg (by norm_num) (tp_pos ht _).le)

lemma total {j : ℕ} (ht : 1 ≤ T) (hj : (j:ℝ) ≤ 2*tp T 5)
    (hq : 8 ≤ q) (he : 12*tp T 5 ≤ tp T 1000) :
    (4*(j:ℝ)+4)*T^(-20*q) ≤ T^(-10*q) := by
  have hm : 4*(j:ℝ)+4 ≤ T^(10*q) :=
    calc
      _ ≤ 12*tp T 5 := by linarith only [hj,one_le_tp ht (by norm_num : (0:ℝ) ≤ 5)]
      _ ≤ tp T 1000 := he
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ T^(-20*q))).trans_eq ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le ht)]
  congr 1
  ring

lemma complete [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hflo : ∀ w, chordClock μ*|w| - L ≤ velocity P N M w)
    (hK : 1 ≤ K) (hlip : ∀ x y, |velocity P N M x - velocity P N M y| ≤ K*|x-y|)
    (hlim : chordClock μ ≤ K)
    (hV : 1 < V) (hg : 0 < g) (hb : b+2*g = chordClock μ)
    (hv : velocity P N M 0 + L ≤ g*(V-1)) (hq : 8 ≤ q)
    (ht : 1 ≤ T) (hlog : Real.log T ≤ tp T 1) (hθ : tp T (-4) ≤ 1/13)
    (hθb : 4*tp T (-4)*K ≤ b) (hg' : 48*tp T (-1) ≤ g)
    (hh : 2*tp T 411 ≤ tp T 420) (hk : 12*K*tp T 409 ≤ tp T 411)
    (h₁ : 2 ≤ tp T 420) (h₂ : 4*tp T 407 ≤ g*tp T 420)
    (h₃ : 4*tp T 416 ≤ tp T 430) (h₄ : 2*(velocity P N M 0+400)*tp T 420 ≤ tp T 430)
    (h₅ : 12*tp T 5 ≤ tp T 1000)
    (hR : Real.exp (-tp T 420) ≤ T^(-20*q))
    (hf : Tests P N M V (tp T (-4)*tp T 411) (tp T 801) (T^(-20*q)))
    (hl : tp T 420 ≤ (t:ℝ)) (hs : (t:ℝ) ≤ tp T 801)
    (hx : |(x:ℝ)-y| ≤ b*t) :
    P.real (failure N M (velocity P N M) V t x y (tp T 430)) ≤ T^(-10*q) := by
  let v := velocity P N M
  obtain ⟨j,hj,hlow,hup,hpre⟩ := link_stop ht hlog hθ hl hs
  have hcost := link_loss ht hj h₃ h₄
  have h₀ : 0 ≤ v 0 := zero_le_one.trans (speed_bounds hc .output 0).1
  have hξ : 0 ≤ 24*tp T (-6) := mul_nonneg (by norm_num) (tp_pos ht _).le
  refine le_trans (measureReal_mono (miss_mono N M t x y
    (sub_le_sub_left hcost (bestValue v V t ((x:ℝ)-y))))) ?_
  refine le_trans ?_ (total ht hj hq h₅)
  refine iterate hc hflo hK hlip hlim hf (by positivity) hV hg hv (tp_pos ht _) hθ
    (tp_pos ht _) hξ hθb hs j (by linarith only [hb,link_slack ht hj hg'])
    (by linarith only [h₁,hlow]) ?_ hup hR ?_ ?_ x y hx
  · rw [tp_mul ht]
    norm_num
    linarith only [h₂,mul_le_mul_of_nonneg_left hlow hg.le]
  · linarith only [mul_le_mul_of_nonneg_right hup h₀]
  intro i hi
  exact radius ht (hpre i hi) hθ hk hh

end TetrominoDeposition.Sh.Link.Run

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord Run

/-- P:sh-chord, step 2, the prescribed-site estimate in physical time. -/
theorem markRun.{w} : Speed.Comparison.{w} → MarkRun.{w} := by
  intro h μ _ ha Ω _ P _ N M hc v a L b V q _ hflo hb hb' hV hv hq
  let K := max 1 (max (96*Real.exp 1) (chordClock μ))
  have hK : 1 ≤ K := le_max_left _ _
  have hlim : chordClock μ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hlip : ∀ x y, |v x-v y| ≤ K*|x-y| := fun x y =>
    (speed_tilt hc .output x y).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _))
  let g := (a-b)/2
  have hg : 0 < g := by unfold g; linarith
  have hθ := tp_small (by norm_num : (-4:ℝ) < 0) 1 (by norm_num : (0:ℝ) < 1/13)
  filter_upwards [eventually_ge_atTop (1:ℝ),log_below_tp,hθ,
    tp_small (by norm_num : (-4:ℝ) < 0) (4*K) hb,
    tp_small (by norm_num : (-1:ℝ) < 0) 48 hg,
    tp_absorb (by norm_num : (411:ℝ) < 420) 2,
    tp_absorb (by norm_num : (409:ℝ) < 411) (12*K),
    tp_grows (by norm_num : (0:ℝ) < 420) 2,
    tp_shrink (by norm_num : (407:ℝ) < 420) 4 hg,
    tp_absorb (by norm_num : (416:ℝ) < 430) 4,
    tp_absorb (by norm_num : (420:ℝ) < 430) (2*(v 0+400)),
    tp_absorb (by norm_num : (5:ℝ) < 1000) 12,
    tp_absorb (by norm_num : (1:ℝ) < 420) (20*q),
    tests h ha hc hV hq] with T ht hlog hu hθb hg' hh hk h₁ h₂ h₃ h₄ h₅ hd hf
  intro t hl hs x y hx F
  refine ⟨miss_meas hc _ _ _ _,?_⟩
  have hl' : tp T 420 ≤ (t:ℝ) := by
    rw [tp,show (420:ℝ)/1000 = 42/100 by norm_num]
    exact hl
  have hres := Run.complete hc hflo hK hlip hlim hV hg (by unfold g; ring : b+2*g = a) hv hq
    ht hlog (by simpa using hu) (by linarith only [hθb]) hg' hh hk h₁ h₂ h₃ h₄ h₅
    (depth_rare ht hlog hq hd) hf hl' hs hx
  rw [show tp T 430 = T^((43:ℝ)/100) by unfold tp; norm_num] at hres
  exact hres

end TetrominoDeposition.Sh.Link
