/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofUniform.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.MeanLimit
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Faces

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Diameter Shells.Dual

universe u

/-- L:tt-uniform-tilt for ordinary histories in any window of the axis, with
either layer at each end. The threshold on r does not depend on M. -/
def FullTilt (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∀ D P₀ ξ : ℝ, 0 < D → 0 < P₀ → 0 < ξ → ∃ C c M₀ r₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ M₀ ∧ S.t₀ ≤ r₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks 1 P N M →
      let f := Prod.map (Cell.stored N M) (Cell.stored N M)
      ∀ K r e z p : ℝ, M₀ ≤ K → r₀ ≤ r → |p| ≤ P₀ →
        (P.prod P).real {w | ¬ ∀ (a b : Layer) (q : History),
          IsLayer none a → IsLayer none b → time a = e → time b = e + K*r →
          q.Across (f w) none a b → |(q.start:ℝ) - z| ≤ D * K * S.B r ^ 2 →
          p * q.displacement / S.B r - III2.cost (v 0) q ≤
            K * r * kappa v (p/S.B r) + ξ * K * S.B r} ≤ C * Real.exp (-(c*K))

/-- L:tt-uniform-tilt. -/
theorem tilt_bound
    (paths : Facts.{u}) {S : Scales} {v : ℝ → ℝ} (hv : III2.Speed.{u} v)
    (hS : S.Physical v) (hF : III2.FixedTails.{u} (v 0) S.B)
    (hd : TwoBins.{u} (v 0) S) : FullTilt.{u} S v := by
  intro D P₀ ξ hD hP hξ
  have hst : Standing S v := ⟨hS,hv.1,hv.2.1⟩
  have hP' : 0 ≤ 2*P₀ := by positivity
  obtain ⟨L,hL,hbin⟩ := bin_moment.{u} paths hv hS hF hd hP'
  obtain ⟨C,r₂,hC,hr₂,hmean⟩ := mean_bounds.{u} paths hS hF hP'
  obtain ⟨H,hH,hw⟩ := weight_sum
  let ε := ξ/32
  have hε : 0 < ε := by positivity
  obtain ⟨m₁,_,hlim⟩ := mean_limit.{u} paths hv hS hF hd (2*P₀) ε hε
  let Q := L+C+ε+1
  have hQ : 1 ≤ Q := by simp only [Q]; linarith
  let x := min (1/4) (ε/(2*Q))
  have hx : 0 < x := lt_min (by norm_num) (by positivity)
  have hx₁ : x ≤ 1/4 := min_le_left _ _
  have hx₂ : 2*x*Q ≤ ε := by
    have : x ≤ ε/(2*Q) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  let A := max (1/x^2) (Real.log (2*H)/ε)
  have hA : 0 < A := lt_max_of_lt_left (by positivity)
  have hA₁ : 1 ≤ A*(x*x) := by
    have : 1/x^2 ≤ A := le_max_left _ _
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hA₂ : Real.log (2*H)/A ≤ ε := by
    have : Real.log (2*H)/ε ≤ A := le_max_right _ _
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hA]
    linarith
  obtain ⟨m₀,hbin⟩ := hbin x x A hx hx₁ hx.le (by linarith) hA
  let m := max (max m₀ m₁) 1
  have hm₁ : 1 ≤ m := le_max_right _ _
  obtain ⟨hxm,r₁,hr₁,hbin⟩ := hbin m ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨r₃,_,hlim⟩ := hlim m ((le_max_right _ _).trans (le_max_left _ _))
  have hm' : (0:ℝ) < m := by exact_mod_cast hm₁
  set g := ⌈x*m⌉₊
  have hg₁ : (g:ℝ) ≤ 2*(x*m) := by
    have : (g:ℝ) < x*m+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hg₂ : (g:ℝ) ≤ m/2 := hg₁.trans (by nlinarith)
  have hgm : g ≤ m := by
    have : (g:ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hl : ((m-g:ℕ):ℝ) = m-g := Nat.cast_sub hgm
  have hl₀ : (0:ℝ) < ((m-g:ℕ):ℝ) := by rw [hl]; linarith
  have hl₁ : 1 ≤ m-g := by exact_mod_cast hl₀
  let c := A*ξ/(4*m)
  have hc : 0 < c := by positivity
  refine ⟨(2*D+2)*(2/c),c/2,((m-g:ℕ):ℝ),max (max r₁ r₂) r₃,by positivity,by positivity,
    by exact_mod_cast hl₁,hr₁.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro Ω _ P _ N M hk f K r e z p hK hr hp
  have hr₀ : S.t₀ ≤ r := hr₁.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hr)
  have hr' : 0 < r := hS.t₀_pos.trans_le hr₀
  have hK₁ : 1 ≤ K := le_trans (by exact_mod_cast hl₁) hK
  obtain ⟨n,ρ,hn,hρ₁,hρ₂,hρ⟩ := adjust_duration hl₁ hK hr'
  obtain ⟨hB₁,hB₂⟩ := scale_double hS hr₀ hρ₁ hρ₂
  have hB := hS.pos r hr'
  have hB' : 0 < S.B ρ := hB.trans_le hB₁
  have hρ₀ : (0:ℝ) < ρ := hr'.trans_le hρ₁
  let p' := p*S.B ρ/S.B r
  have hpp : p'/S.B ρ = p/S.B r := by simp only [p']; field_simp
  have hp' : |p'| ≤ 2*P₀ := by
    simp only [p']
    rw [abs_div,abs_mul,abs_of_pos hB,abs_of_pos hB',div_le_iff₀ hB]
    calc |p| * S.B ρ ≤ P₀*(2*S.B r) := mul_le_mul hp hB₂ hB'.le hP.le
      _ = _ := by ring
  have k₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans (hr.trans hρ₁)
  have k₂ := ((le_max_right _ _).trans (le_max_left _ _)).trans (hr.trans hρ₁)
  have k₃ := (le_max_right _ _).trans (hr.trans hρ₁)
  obtain ⟨-,hb,-⟩ := hmean Ω P N M hk m ρ p' hm₁ k₂ hp'
  have hlim : |meanAt P N M S v m ρ p'-gainAt S v ρ p'| ≤ ε := hlim Ω P N hk.1 ρ p' k₃ hp'
  have hZ := hbin Ω P N M hk ρ p' k₁ hp'
  let a₀ := meanAt P N M S v m ρ p'
  let k := gainAt S v ρ p'
  have hkgain : S.B ρ*k = ρ*kappa v (p/S.B r) := by
    simp only [k,gainAt]
    rw [hpp]
    field_simp
  have hk₀ : 0 ≤ k := div_nonneg (mul_nonneg hρ₀.le (hst.kappa_nonneg _)) hB'.le
  have ha₁ : a₀ ≤ k+ε := by linarith [(abs_le.mp hlim).2]
  have hk₁ : k ≤ C+ε := by linarith [(abs_le.mp hlim).1,(abs_le.mp hb).2]
  let U := x*m*S.B ρ^2
  have hU : 0 < U := by positivity
  have hU₁ : S.B r^2 ≤ U := by
    have h₁ : S.B r^2 ≤ S.B ρ^2 := pow_le_pow_left₀ hB.le hB₁ 2
    have h₂ := mul_le_mul_of_nonneg_right hxm (sq_nonneg (S.B ρ))
    simp only [U]
    linarith
  let b := m*S.B ρ
  have hbpos : 0 < b := by positivity
  have hθ : x/S.B ρ*U/b = x*x := by simp only [U,b]; field_simp
  let I := nearBins z (D*K*S.B r^2) U
  have hsum := tilt_sum ((Cell.stored_meas hk).prodMap (Cell.stored_meas hk))
    (clockLawSupply axisShift 1 Ω P N M hk)
    ((lineInput.{u}.2.2 1 zero_lt_one Ω P N M hk).mono fun w hw => (lineInput.{u}.2.1 _ hw.1).1)
    hA (by positivity) (by linarith : 0 < H) hbpos (by positivity) hU (mul_pos hl₀ hρ₀)
    (by rw [hθ]; exact hw _ hA₁) hZ e hn I (c*K)
  have hcard : (I.card:ℝ)*Real.exp (-(c*K)) ≤ (2*D+2)*(2/c)*Real.exp (-(c/2*K)) := by
    have h₁ : (I.card:ℝ) ≤ (2*D+2)*K := by
      refine (near_card hU (by positivity)).trans ?_
      have h₂ : D*K*S.B r^2/U ≤ D*K := by
        rw [div_le_iff₀ hU]
        exact mul_le_mul_of_nonneg_left hU₁ (by positivity)
      linarith
    have h₂ : K ≤ 2/c*Real.exp (c/2*K) := by
      have h₃ := Real.add_one_le_exp (c/2*K)
      have h₄ : K = 2/c*(c/2*K) := by field_simp
      calc K = 2/c*(c/2*K) := h₄
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (I.card:ℝ)*Real.exp (-(c*K)) ≤
          (2*D+2)*(2/c*Real.exp (c/2*K))*Real.exp (-(c*K)) := by
            refine mul_le_mul_of_nonneg_right (h₁.trans ?_) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = (2*D+2)*(2/c)*(Real.exp (c/2*K)*Real.exp (-(c*K))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (hsum.trans hcard)
  filter_upwards [lineInput.{u}.2.2 1 zero_lt_one Ω P N M hk,Interior.quiet_line hk (e+K*r)]
    with w hreg hquiet hbad hgood
  refine hbad fun a₁ b₁ q ha hb' hae hbe hq hz => ?_
  obtain ⟨q',h₁,h₂,h₃,h₄⟩ := any_layers hreg.1 (lineInput.{u}.2.1 _ hreg.1).1
    (by positivity : 0 < K*r) hquiet ha hb' hae hbe hq (v 0)
  have h₅ := hgood q' (by rw [hρ]; exact h₁) (by rw [h₂]; exact near_mem hU hz)
  have hdisp : q'.displacement = q.displacement := by
    rw [History.displacement,History.displacement,h₂,h₃]
  have hlog : Real.log (2*Real.exp (A*(a₀+L*(x+x)))*H)/A = Real.log (2*H)/A+(a₀+L*(x+x)) := by
    rw [mul_right_comm,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp]
    field_simp
  rw [hdisp,hpp] at h₅
  change _ ≤ n*(Real.log (2*Real.exp (A*(a₀+L*(x+x)))*H)/A+x/S.B ρ*U/b)+c*K/A at h₅
  rw [hθ,hlog,div_le_iff₀ hbpos] at h₅
  have hnm : (n:ℝ)*m ≤ 2*K :=
    interval_count n.cast_nonneg hr' hρ₁ hg₂ hm'.le (by rw [← hl]; exact hρ)
  have hgain : n*(m-g)*(S.B ρ*k) = K*r*kappa v (p/S.B r) := by
    rw [hkgain,← hρ,hl]
    ring
  have hrate := rate_error n.cast_nonneg hm' hx hx₁ hξ rfl hx₂ hA₂ ha₁ hk₀ hk₁ hg₁ hB' hB hB₂
    (zero_lt_one.trans_le hK₁) hnm
  rw [hgain] at hrate
  have hy : c*K/A*b ≤ ξ/2*K*S.B r := by
    have h₆ : c*K/A*b = ξ/4*K*S.B ρ := by simp only [c,b]; field_simp
    have h₇ : ξ/4*K*S.B ρ ≤ ξ/4*K*(2*S.B r) := mul_le_mul_of_nonneg_left hB₂ (by positivity)
    rw [h₆]
    exact h₇.trans_eq (by ring)
  have h₆ : p*q.displacement/S.B r = p/S.B r*q.displacement := by ring
  have h₇ : (n*(Real.log (2*H)/A+(a₀+L*(x+x))+x*x)+c*K/A)*b =
      n*(Real.log (2*H)/A+(a₀+L*(x+x))+x*x)*(m*S.B ρ)+c*K/A*b := by simp only [b]; ring
  rw [h₇] at h₅
  rw [h₆]
  clear_value b c
  linarith only [h₄,h₅,hrate,hy]

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
