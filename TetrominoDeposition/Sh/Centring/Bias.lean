/-
Le Chen. P:sh-chord. The geometric iteration of the physical deficit. Book, Chapters 14 and
20.
-/
module

public import TetrominoDeposition.Sh.Centring.Mean
public import TetrominoDeposition.Cell.BiasBoundIterate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring

open Graphical Cell Cell.Chord

variable {g : ℝ → ℝ} {h : TailParameters} {a u r t : ℝ}

lemma two_thirds : (2:ℝ)/3 ≤ (1/2:ℝ)^((4:ℝ)/7) := by
  refine le_of_pow_le_pow_left₀ (by decide : (7:ℕ) ≠ 0) (by positivity) ?_
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

lemma scale_step (hh : h.Valid) (hd : h.δ+h.ε ≤ 1/14) (hv : ConvexOn ℝ univ g)
    (hu : |u| < a) (ht : 1 ≤ t)
    (hr : 1 ≤ r) (hr' : r < 2) :
    heightScale h g a u (r*t) 1 ≤ 3/2*heightScale h g a u t 1 := by
  have hp : 0 < t := by linarith only [ht]
  have hq : 0 < r := by linarith only [hr]
  have hl : t ≤ r*t := le_mul_of_one_le_left hp.le hr
  have hy := (Slope.envelope_ratios hh hv hu ht le_rfl hl).1
  have hs := zero_lt_one.trans_le (Slope.scale_solution hh hv hu (ht.trans hl) le_rfl).1
  rw [div_mul_cancel_right₀ hp.ne'] at hy
  have hz : (1/2:ℝ) ≤ r⁻¹ := by
    rw [one_div]; exact inv_anti₀ hq hr'.le
  have hx : (2:ℝ)/3 ≤ (r⁻¹)^((1:ℝ)/2+h.δ+h.ε) :=
    two_thirds.trans ((Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by linarith only [hd])).trans
      (Real.rpow_le_rpow (by norm_num) hz (by linarith only [hh.hδ,hh.hε])))
  have hb := (le_div_iff₀ hs).mp (hx.trans hy)
  linarith only [hb]

/-- Iteration over the factor 2−η uses the deficit bound at every larger duration. -/
theorem bias.{v} (deficit : MarkJoinDeficit.{v}) : MarkBiasBound.{v} := by
  intro μ _ hμ o a κ c ha hc hκ
  obtain ⟨η,hη,hη',hh⟩ := deficit μ hμ o a κ c ha hc hκ
  have high : ∀ᶠ H : ℕ in atTop, 204000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hh,high] with H hH hh'
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hH
  filter_upwards [eventually_ge_atTop (max 1 Y)] with X hX
  intro T hT Ω _ P _ N M hm g hmargin K ζ hk hz hz' h hu u hw _
  let F := scoreFromZero N M .output (o+u) 0
  have hP : h.Valid := powers_valid hh' hk hz hz'
  have hd : h.δ+h.ε ≤ 1/14 := by
    have hs := delta_small (K:=K) (ζ:=ζ) hh'
    have hs' : h.ε = h.δ/8 := rfl
    linarith only [hs,hs']
  have hv : ConvexOn ℝ univ g := Track.convex (speed_convex hm .output) o
  let r : Time := ⟨2-η,by linarith only [hη']⟩
  let X₀ : Time := ⟨max 1 Y,zero_le_one.trans (le_max_left _ _)⟩
  have hr : 1 ≤ r := show (1:ℝ) ≤ 2-η by linarith only [hη']
  have hr' : (r:ℝ) < 2 := show 2-η < 2 by linarith only [hη]
  have h₁ : ∀ t, X₀ ≤ t → 1 ≤ t := fun t ht => (show (1:ℝ) ≤ max 1 Y from le_max_left _ _).trans ht
  have h₂ : ∀ t : Time, X₀ ≤ t → Y ≤ (t:ℝ) :=
    fun t ht => (le_max_right 1 Y).trans ht
  refine Cell.BiasBound.iterate (D := fun t => (t:ℝ)*g u - ∫ ω, F t ω ∂P)
    (S := fun t => heightScale h g a u t 1) (r:=r) (X:=X₀) (B:=g u) hr hr' ?_ ?_ ?_ ?_ T
    (show max 1 Y ≤ (T:ℝ) from hT ▸ hX)
  · intro t ht
    exact hY t (h₂ t ht) t (r*t) rfl rfl Ω P N M hm hmargin K ζ hk hz hz' hu u hw
  · intro t ht
    rw [NNReal.coe_mul]
    exact scale_step hP hd hv hw (h₁ t ht) hr hr'
  · exact fun t ht => zero_le_one.trans
      (Slope.scale_solution hP hv hw (NNReal.coe_le_coe.mpr (h₁ t ht)) le_rfl).1
  · intro t _
    have hn : 0 ≤ ∫ ω, F t ω ∂P := integral_nonneg_of_ae
      ((search_event hm.1).mono fun ω ho => lineScore_nonneg ho.1 ho.2)
    linarith only [hn,mul_comm (t:ℝ) (g u)]

end TetrominoDeposition.Sh.Link.Centring
