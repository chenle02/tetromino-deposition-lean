/-
Le Chen. The mean of the tilted maximum over many intervals tends to K_r(p). Book,
Chapter 16 (E:tt-index-mgf and E:tt-speed).
-/
module

public import TetrominoDeposition.Shells.Tilted.BinMoment
public import TetrominoDeposition.Cell.BiasScale
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology

namespace TetrominoDeposition.Shells.Tilted

open Graphical (Counts Time)
open Variables (Scales kappa)
open Diameter TetrominoDeposition.Shells.Dual

universe u

/-- An exponential tail beyond c at the scale k bounds the mean by c + k. -/
lemma mean_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {c k : ℝ} (hX : Integrable X P) (hk : 0 < k)
    (h : ∀ y : ℝ, 0 < y → P.real {ω | c+k*y < X ω} ≤ Real.exp (-y)) : ∫ ω, X ω ∂P ≤ c+k := by
  let Y := fun ω => max ((X ω-c)/k) 0
  have hY : Integrable Y P := ((hX.sub (integrable_const c)).div_const k).pos_part
  have h₁ : ∫ ω, Y ω ∂P ≤ 1 := by
    rw [hY.integral_eq_integral_meas_lt (Eventually.of_forall fun ω => le_max_right _ _)]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
      (integrableOn_exp_neg_Ioi 0) ?_).trans_eq integral_exp_neg_Ioi_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    refine (measureReal_mono fun ω hω => ?_).trans (h y hy)
    have hω : y < max ((X ω-c)/k) 0 := hω
    have h₀ : (0:ℝ) < y := hy
    rcases lt_max_iff.mp hω with h₁ | h₁
    · rw [lt_div_iff₀ hk] at h₁
      change c+k*y < X ω
      linarith
    · linarith
  have h₂ : ∀ ω, X ω ≤ c+k*Y ω := fun ω => by
    have := le_max_left ((X ω-c)/k) 0
    rw [div_le_iff₀ hk] at this
    change X ω-c ≤ Y ω*k at this
    linarith
  have h₃ : Integrable (fun ω => c+k*Y ω) P := (integrable_const _).add (hY.const_mul _)
  refine (integral_mono hX h₃ h₂).trans ?_
  rw [integral_add (integrable_const _) (hY.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul]
  nlinarith

lemma bias_small (τ : Time) (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => Cell.biasScale (n*τ)/n) atTop (𝓝 0) := by
  have hτ' : (0:ℝ) < τ := hτ
  have hx : Tendsto (fun n : ℕ => 2+(n:ℝ)*τ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hτ')
  have h₁ : Tendsto (fun n : ℕ => Real.sqrt (Real.log (2+(n:ℝ)*τ)/(2+(n:ℝ)*τ))) atTop (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx).sqrt
    simpa using this
  have h₂ := h₁.mul_const (2+(τ:ℝ))
  rw [zero_mul] at h₂
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ h₂
  · exact div_nonneg (Cell.biasScale_pos _).le n.cast_nonneg
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : (0:ℝ) < n := by linarith
    set x : ℝ := 2+(n:ℝ)*τ
    have hx₀ : 2 < x := by simp only [x]; linarith [mul_pos hn₀ hτ']
    have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h₃ : Cell.biasScale (n*τ) ≤ x*Real.sqrt (Real.log x/x) := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [Cell.biasScale_square,mul_pow,Real.sq_sqrt (div_nonneg hl (by linarith))]
      have h₄ : (((n:Time)*τ:Time):ℝ) = n*τ := by push_cast; rfl
      rw [h₄]
      calc (1+(n:ℝ)*τ)*Real.log (2+n*τ) ≤ x*Real.log x :=
            mul_le_mul_of_nonneg_right (by simp only [x]; linarith) hl
        _ = _ := by field_simp
    rw [div_le_iff₀ hn₀]
    refine h₃.trans ?_
    have h₅ : x ≤ (2+τ)*n := by simp only [x]; nlinarith
    calc x*Real.sqrt (Real.log x/x) ≤ ((2+τ)*n)*Real.sqrt (Real.log x/x) := by gcongr
      _ = _ := by ring

/-- The rate of the sum over the lists of bins is at least the speed gain. -/
theorem rate_bound (hdef : Cell.ScoreDeficit.{u}) {α : unitInterval} (hα : 0 < (α:ℝ))
    {v : ℝ → ℝ} (hv : Cell.CommonVelocityOn.{u} α v)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} (hm : MarkedClocks α P N M)
    {A G H h l b U : ℝ} {τ : Time} (hA : 0 < A) (hG : 0 < G) (hH : 0 < H) (hb : 0 < b)
    (hl : 0 ≤ l) (hU : 0 < U) (hτ : 0 < τ)
    (hw : ∀ s : Finset ℤ, ∑ d ∈ s, Real.exp (-(A*(l*U/b)*|(d:ℝ)|)) ≤ H)
    (hZ : TiltBins A G (v 0) h l b U τ (P.prod P)
      (Prod.map (Cell.stored N M) (Cell.stored N M))) :
    τ*kappa v h ≤ b*(Real.log (G*H)/A+l*U/b) := by
  let f := Prod.map (Cell.stored N M) (Cell.stored N M)
  let R := Real.log (G*H)/A+l*U/b
  have hs := Cell.stored_meas hm
  have hcut : ∀ᵐ w ∂P.prod P, Cutting (f w) := by
    filter_upwards [lineInput.{u}.2.2 α hα Ω P N M hm] with w hw
    exact (lineInput.{u}.2.1 _ hw.1).1
  obtain ⟨C,hC,hdef⟩ := hdef α hα |h| (abs_nonneg h)
  have hdef := fun t => (hdef Ω P N M hm h le_rfl 0 t).2.2
  simp only [hv Ω P N M hm] at hdef
  have key : ∀ n : ℕ, 1 ≤ n → n*(τ*kappa v h) ≤ n*(b*R)+b/A+C*Cell.biasScale (n*τ) := by
    intro n hn
    have ht : (((n:Time)*τ:Time):ℝ) = n*τ := by push_cast; rfl
    have hi : Integrable (excess N M v h (n*τ)) P :=
      (Cell.lineScore_mean (Cell.cell_inputs hm) 0 (Cell.initialWindow (n*τ)) .output h).1.sub
        (integrable_const _)
    have h₁ : ∫ ω, excess N M v h (n*τ) ω ∂P ≤ n*(b*R)+b/A := by
      refine mean_of_tail hi (by positivity) fun y hy => ?_
      have h₂ := tilt_sum (hs.prodMap hs) (clockLawSupply axisShift α Ω P N M hm) hcut hA hG hH hb
        hl hU (by exact_mod_cast hτ) hw hZ (-(n*τ)) hn {0} y
      rw [Finset.card_singleton,Nat.cast_one,one_mul] at h₂
      refine le_trans ?_ h₂
      have h₃ : (P.prod P).real (univ ×ˢ {ω | n*(b*R)+b/A*y < excess N M v h (n*τ) ω}) =
          P.real {ω | n*(b*R)+b/A*y < excess N M v h (n*τ) ω} := by
        rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul,measureReal_def]
      rw [← h₃]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [excess_greatest hm v] with w hw' hbad hgood
      obtain ⟨q,hq,he⟩ := (hw' (n*τ) h).1
      change h*q.displacement-q.cost (v 0) = _ at he
      have h₄ := hgood q (by rw [← ht]; exact hq.1) (by simp [hq.2])
      rw [he,div_le_iff₀ hb] at h₄
      have h₅ : n*(b*R)+b/A*y < excess N M v h (n*τ) w.2 := hbad.2
      have h₆ : (n*(Real.log (G*H)/A+l*U/b)+y/A)*b = n*(b*R)+b/A*y := by
        simp only [R]
        ring
      linarith
    have h₂ : ∫ ω, excess N M v h (n*τ) ω ∂P =
        (∫ ω, Cell.scoreFromZero N (Cell.marks ∘ M) .output h 0 (n*τ) ω ∂P)-n*τ*v 0 := by
      have h₃ : Integrable (Cell.scoreFromZero N (Cell.marks ∘ M) .output h 0 (n*τ)) P := by
        refine (hi.add (integrable_const (n*τ*v 0))).congr (Eventually.of_forall fun ω => ?_)
        change _-(((n:Time)*τ:Time):ℝ)*v 0+_ = _
        rw [ht]
        ring
      change ∫ ω, _-(((n:Time)*τ:Time):ℝ)*v 0 ∂P = _
      rw [integral_sub h₃ (integrable_const _),integral_const,probReal_univ,one_smul,ht]
    have h₃ := hdef (n*τ)
    rw [ht] at h₃
    rw [h₂] at h₁
    unfold kappa
    linarith
  have h₁ : Tendsto (fun n : ℕ => b*R+(b/A)/n+C*(Cell.biasScale (n*τ)/n)) atTop
      (𝓝 (b*R+0+C*0)) :=
    ((tendsto_const_nhds).add (tendsto_const_div_atTop_nhds_zero_nat _)).add
      ((bias_small τ hτ).const_mul C)
  rw [mul_zero,add_zero,add_zero] at h₁
  refine ge_of_tendsto h₁ ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have h₂ := key n hn
  have h₃ : b*R+(b/A)/n+C*(Cell.biasScale (n*τ)/n) =
      (n*(b*R)+b/A+C*Cell.biasScale (n*τ))/n := by field_simp
  rw [h₃,le_div_iff₀ hn₀]
  linarith

/-- E:tt-speed. -/
theorem mean_limit (hdef : Cell.ScoreDeficit.{u}) (joins : Ring.Joins.{u}) {α : unitInterval}
    (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ} (hv : Cell.CommonVelocityOn.{u} α v)
    (hS : S.Physical v) (hF : Cell.FixedTailBounds.{u} α v S.B)
    (hd : Ring.Join.Directions.{u} α (v 0) S.B) : MeanLimit.{u} α S v := by
  intro P₀ ε hε
  have hst : Standing S v := dualStanding.{u} α v hv S hS
  obtain ⟨L,hL,hbin⟩ := bin_moment.{u} joins hα hv hS hF hd (abs_nonneg P₀)
  obtain ⟨C,r₂,hC,hr₂,hmean⟩ := mean_bounds.{u} hα hS hF (abs_nonneg P₀)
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
  refine ⟨max m₀ 1,fun m hm => ?_⟩
  have hm₁ : 1 ≤ m := (le_max_right _ _).trans hm
  obtain ⟨hxm,r₁,hr₁,hbin⟩ := hbin m ((le_max_left _ _).trans hm)
  refine ⟨max r₁ r₂,?_⟩
  intro Ω _ P _ N M hk r p hr hp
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
    obtain ⟨_,-,hdef'⟩ := hdef α hα |p/S.B r| (abs_nonneg _)
    have h₁ := (hdef' Ω P N M hk (p/S.B r) le_rfl 0 (m*r)).2.1
    simp only [hv Ω P N M hk] at h₁
    have ht : (((m:Time)*r:Time):ℝ) = m*r := by push_cast; rfl
    have h₂ : ∫ ω, excess N M v (p/S.B r) (m*r) ω ∂P =
        (∫ ω, Cell.scoreFromZero N (Cell.marks ∘ M) .output (p/S.B r) 0 (m*r) ω ∂P)-m*r*v 0 := by
      have h₃ : Integrable (Cell.scoreFromZero N (Cell.marks ∘ M) .output (p/S.B r) 0 (m*r)) P :=
        (Cell.lineScore_mean (Cell.cell_inputs hk) 0 (Cell.initialWindow (m*r)) .output
          (p/S.B r)).1
      change ∫ ω, _-(((m:Time)*r:Time):ℝ)*v 0 ∂P = _
      rw [integral_sub h₃ (integrable_const _),integral_const,probReal_univ,one_smul,ht]
    rw [ht] at h₁
    change (∫ ω, excess N M v (p/S.B r) (m*r) ω ∂P)/(m*S.B r) ≤ K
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
  have key := rate_bound.{u} hdef hα hv hk hA (by positivity) (by linarith : 0 < H) hD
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

end TetrominoDeposition.Shells.Tilted
