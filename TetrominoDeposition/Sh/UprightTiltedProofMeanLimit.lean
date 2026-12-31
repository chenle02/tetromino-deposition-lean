/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Pass from finite
tilted means to the speed uniformly on compact slope intervals. Adapted from
Shells.Tilted.MeanLimit.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofRate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Diameter TetrominoDeposition.Shells.Dual

universe u
/-- E:tt-speed. -/
theorem mean_limit
    (paths : UprightPaths.{u}) {S : Scales} {v : ℝ → ℝ} (hv : Upright.Speed.{u} v)
    (hS : S.Physical v) (hF : Upright.FixedTails.{u} (v 0) S.B)
    (hd : Upright.TwoBins.{u} (v 0) S) : Upright.MeanLimit.{u} S v := by
  intro P₀ ε hε
  have hst : Standing S v := ⟨hS,hv.1,hv.2.1⟩
  obtain ⟨L,hL,hbin⟩ := bin_moment.{u} paths hv hS hF hd (abs_nonneg P₀)
  obtain ⟨C,r₂,hC,hr₂,hmean⟩ := mean_bounds.{u} paths hS hF (abs_nonneg P₀)
  obtain ⟨H,hH,hw⟩ := weight_sum
  let Q := L+C+ε+1
  have hQ : 1 ≤ Q := by simp only [Q]; linarith
  let x := min (1/4) (ε/(16*Q))
  have hx : 0 < x := lt_min (by norm_num) (by positivity)
  have hx₁ : x ≤ 1/4 := min_le_left _ _
  have hx₂ : x*Q ≤ ε/16 := by
    have : x ≤ ε/(16*Q) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hx₃ : x ≤ ε/16 := by nlinarith
  let A := max (1/x^2) (4*Real.log (2*H)/ε)
  have hA : 0 < A := lt_max_of_lt_left (by positivity)
  have hA₁ : 1 ≤ A*(x*x) := by
    have : 1/x^2 ≤ A := le_max_left _ _
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hA₂ : Real.log (2*H)/A ≤ ε/4 := by
    have : 4*Real.log (2*H)/ε ≤ A := le_max_right _ _
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hA]
    linarith
  obtain ⟨m₀,hbin⟩ := hbin x x A hx hx₁ hx.le (by linarith) hA
  refine ⟨max m₀ 1,le_max_right _ _,fun m hm => ?_⟩
  have hm₁ : 1 ≤ m := (le_max_right _ _).trans hm
  obtain ⟨hxm,r₁,hr₁,hbin⟩ := hbin m ((le_max_left _ _).trans hm)
  refine ⟨max r₁ r₂,hr₁.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hn r p hr hp
  let M : Ω → Cell.Bits := fun _ => full
  have hk : MarkedClocks 1 P N M := Mix.plain_clocks hn
  have hp' : |p| ≤ |P₀| := hp.trans (le_abs_self _)
  have hr₀ : (0:ℝ) < r := hS.t₀_pos.trans_le (hr₁.trans ((le_max_left _ _).trans hr))
  have hB := hS.pos r hr₀
  have hm' : (0:ℝ) < m := by exact_mod_cast hm₁
  have hD : 0 < m*S.B r := by positivity
  obtain ⟨hi,hb,-⟩ := hmean Ω P N M hk m r p hm₁ ((le_max_right _ _).trans hr) hp'
  have hZ := hbin Ω P N M hk r p ((le_max_left _ _).trans hr) hp'
  let a := meanAt P N M S v m r p
  let K := gainAt S v r p
  have hK : r*kappa v (p/S.B r) = S.B r*K := by
    simp only [K,gainAt]
    field_simp
  have hK₀ : 0 ≤ K := div_nonneg (mul_nonneg hr₀.le (hst.kappa_nonneg _)) hB.le
  have hup : a ≤ K := by
    have h₁ := ((hv.2.2.2 Ω P N hn).2 (p/S.B r)).2.1 (m*r)
    have ht : (((m:Time)*r:Time):ℝ) = m*r := by push_cast; rfl
    have h₂ : ∫ ω, barExcess N M v (p/S.B r) (m*r) ω ∂P =
        (∫ ω, field N (m*r) (p/S.B r) 0 ω ∂P)-m*r*v 0 := by
      have h₃ := field_int hn (m*r) (p/S.B r) 0
      unfold barExcess
      rw [integral_sub h₃ (integrable_const _),integral_const,probReal_univ,one_smul,ht]
    rw [ht] at h₁
    change (∫ ω, barExcess N M v (p/S.B r) (m*r) ω ∂P)/(m*S.B r) ≤ K
    rw [div_le_iff₀ hD,h₂]
    have h₃ : K*(m*S.B r) = m*(r*kappa v (p/S.B r)) := by rw [hK]; ring
    rw [h₃]
    unfold kappa
    linarith
  set g := ⌈x*m⌉₊
  have hg₁ : (g:ℝ) ≤ 2*(x*m) := by
    have : (g:ℝ) < x*m+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hg₂ : (g:ℝ) ≤ m/2 := hg₁.trans (by nlinarith)
  have hgm : g ≤ m := by
    have : (g:ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hl : ((m-g:ℕ):ℝ) = m-g := Nat.cast_sub hgm
  let τ : Time := (m-g:ℕ)*r
  have hτ : (τ:ℝ) = (m-g:ℕ)*r := by
    simp only [τ,NNReal.coe_mul,NNReal.coe_natCast]
  have hτ₀ : 0 < τ := by
    have : (0:ℝ) < τ := by rw [hτ,hl]; exact mul_pos (by linarith) hr₀
    exact this
  have hθ : x/S.B r*(x*m*S.B r^2)/(m*S.B r) = x*x := by field_simp
  rw [← hτ] at hZ
  have key := rate_bound.{u} paths hv hk hA (by positivity) (by linarith : 0 < H) hD
    (by positivity) (by positivity) hτ₀ (by rw [hθ]; exact hw _ hA₁) hZ
  have hlog : Real.log (2*Real.exp (A*(a+L*(x+x)))*H)/A = Real.log (2*H)/A+(a+L*(x+x)) := by
    rw [mul_right_comm,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp]
    field_simp
  change (τ:ℝ)*_ ≤ m*S.B r*(Real.log (2*Real.exp (A*(a+L*(x+x)))*H)/A+_) at key
  rw [hθ,hlog,hτ,mul_assoc,hK,hl] at key
  let e := Real.log (2*H)/A+L*(x+x)+x*x
  have key : (m-g)*K ≤ m*(a+e) := by
    refine le_of_mul_le_mul_left ?_ hB
    calc _ = (m-g)*(S.B r*K) := by ring
      _ ≤ _ := key
      _ = _ := by simp only [e]; ring
  have hLx : L*x ≤ ε/16 := by
    refine le_trans ?_ hx₂
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by simp only [Q]; linarith) hx.le
  have he : e ≤ ε/2 := by
    have : x*x ≤ x := by nlinarith
    simp only [e]
    linarith
  have ha : a ≤ C := (abs_le.mp hb).2
  have hK₁ : K ≤ 2*(C+ε) := by
    have h₁ : m/2*K ≤ (m-g)*K := mul_le_mul_of_nonneg_right (by linarith) hK₀
    have h₂ : m*(a+e) ≤ m*(C+ε) := mul_le_mul_of_nonneg_left (by linarith) hm'.le
    have h₃ : m/2*K ≤ m/2*(2*(C+ε)) := by linarith
    exact le_of_mul_le_mul_left h₃ (by positivity)
  have hfin : K ≤ a+e+ε/4 := by
    have h₁ : g*K ≤ 2*(x*m)*(2*(C+ε)) := mul_le_mul hg₁ hK₁ hK₀ (by positivity)
    have h₂ : x*(C+ε) ≤ ε/16 := le_trans
      (mul_le_mul_of_nonneg_left (by simp only [Q]; linarith) hx.le) hx₂
    have h₃ : 2*(x*m)*(2*(C+ε)) ≤ m*(ε/4) := by
      have := mul_le_mul_of_nonneg_left h₂ hm'.le
      linarith
    refine le_of_mul_le_mul_left ?_ hm'
    linarith
  change |a-K| ≤ ε
  rw [abs_le]
  constructor <;> linarith

end TetrominoDeposition.Sh.Upright.TiltedPanel
