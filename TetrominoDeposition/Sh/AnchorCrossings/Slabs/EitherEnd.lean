/- Le Chen. III.3, Chapter 20. Adapted from Shells.Costs.EitherEnd and Steep for the anchor
reward and one pair of clock laws. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.Depth

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace TetrominoDeposition.Sh.Crossing.Slab
open Shells
open Cell (AxisZ)
open Variables (Scales kappa Shape)
open Refill (cost)
open Costs (sum_two_sided layer_mono before_le le_before)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ}

theorem either_end (h : Dual.Standing S v) (hT : TiltAt P f S v)
    (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    {D P₀ : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P₀) :
    ∃ r₀ : ℝ, S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → ∃ C : ℝ, 0 < C ∧
        ∀ K a z y : ℝ, 1 ≤ K → 0 ≤ y →
          P.real {w | ¬ ∀ q : History, Diameter.panel a (K*r) (f w) q →
            (|(q.start:ℝ)-z| ≤ D*K*S.B r^2 ∨ |(q.finish:ℝ)-z| ≤ D*K*S.B r^2) →
              P₀*|(q.displacement:ℝ)|/S.B r-C*(K+y)*S.B r ≤ cost (v 0) q} ≤
                C*Real.exp (-y) := by

  obtain ⟨r₀,hr₀,hp'⟩ := depth_slope h hT reg hP
  refine ⟨r₀,hr₀,fun r hr => ?_⟩
  obtain ⟨C,hC,hp⟩ := hp' r hr
  have hS := h.physical
  obtain ⟨A,hA,hsum⟩ := sum_two_sided (q := 1/C) (by positivity)
  refine ⟨max (C*A) (C+2+D),by positivity,?_⟩
  intro K a z y hK hy
  have hK₀ : 0 < K := by linarith only [hK]
  have ht : 0 < r := (lt_of_lt_of_le one_pos hS.t₀_ge).trans_le (hr₀.trans hr)
  have hB := hS.pos r ht
  have hW : 0 < S.B r^2 := pow_pos hB 2
  let w₀ := K*S.B r^2
  have hw₀ : 0 < w₀ := mul_pos hK₀ hW
  let E : ℤ → Set Ω := fun k => {w | ¬ ∀ q : History, Diameter.panel a (K*r) (f w) q →
    |(q.start:ℝ)-(z+k*w₀)| ≤ 1*K*S.W r →
      P₀*|(q.displacement:ℝ)|/S.W r-cost (v 0) q/S.B r ≤
        C*(K+(y+1/C*|(k:ℝ)| * K))-|(q.displacement:ℝ)|/S.W r}
  have hE : ∀ k, P.real (E k) ≤ C*Real.exp (-(y+1/C*|(k:ℝ)| * K)) := fun k =>
    hp K a (z+k*w₀) (y+1/C*|(k:ℝ)| * K) hK (by positivity)
  obtain ⟨hs₁,hs₂⟩ := hsum y K hK
  have hs₃ := hs₁.mul_left C
  have incl : {w | ¬ ∀ q : History, Diameter.panel a (K*r) (f w) q →
      (|(q.start:ℝ)-z| ≤ D*K*S.B r^2 ∨ |(q.finish:ℝ)-z| ≤ D*K*S.B r^2) →
        P₀*|(q.displacement:ℝ)|/S.B r-max (C*A) (C+2+D)*(K+y)*S.B r ≤ cost (v 0) q} ⊆
      ⋃ k, E k := by
    intro w hw
    by_contra hn
    refine hw fun q hq he => ?_
    let k : ℤ := ⌊((q.start:ℝ)-z)/w₀⌋
    have k₁ : (k:ℝ)*w₀ ≤ q.start-z := (le_div_iff₀ hw₀).mp (Int.floor_le _)
    have k₂ : (q.start:ℝ)-z < (k+1)*w₀ := (div_lt_iff₀ hw₀).mp (Int.lt_floor_add_one _)
    have hnk : w ∉ E k := fun hh => hn (mem_iUnion.mpr ⟨k,hh⟩)
    have g := not_not.mp hnk q hq (by
      change |(q.start:ℝ)-(z+k*w₀)| ≤ 1*K*S.B r^2
      rw [abs_le,one_mul]
      constructor <;> [linarith only [k₁,hw₀]; linarith only [k₂]])
    let d := |(q.displacement:ℝ)|
    have g' : P₀*d/S.B r^2-cost (v 0) q/S.B r ≤
        C*(K+(y+1/C*|(k:ℝ)| * K))-d/S.B r^2 := g
    have hk : |(k:ℝ)| * w₀ ≤ d+(1+D)*w₀ := by
      have h₁ : |(q.start:ℝ)-z| ≤ d+D*w₀ := by
        have e : D*K*S.B r^2 = D*w₀ := by simp only [w₀]; ring
        rw [e] at he
        rcases he with h | h
        · linarith only [h,abs_nonneg (q.displacement:ℝ)]
        · have e₁ : (q.start:ℝ)-z = (q.finish-z)-q.displacement := by
            simp only [History.displacement]; push_cast; ring
          rw [e₁]
          exact (abs_sub _ _).trans (by linarith only [h])
      have h₂ : |(k:ℝ)*w₀| ≤ |(q.start:ℝ)-z|+w₀ := by
        have e₂ : (k:ℝ)*w₀ = (q.start-z)-((q.start-z)-k*w₀) := by ring
        rw [e₂]
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_le]
        constructor <;> [linarith only [k₁,hw₀]; linarith only [k₂]]
      rw [abs_mul,abs_of_pos hw₀] at h₂
      linarith only [h₁,h₂]
    have hk' : |(k:ℝ)| * K ≤ d/S.B r^2+(1+D)*K := by
      have e : d/S.B r^2+(1+D)*K = (d+(1+D)*w₀)/S.B r^2 := by
        simp only [w₀]; field_simp
      rw [e,le_div_iff₀ hW]
      calc _ = |(k:ℝ)| * w₀ := by simp only [w₀]; ring
        _ ≤ _ := hk
    have hc : C*(K+(y+1/C*|(k:ℝ)| * K)) = C*(K+y)+|(k:ℝ)| * K := by field_simp; ring
    rw [hc] at g'
    have h₃ : P₀*d/S.B r^2-(C+2+D)*(K+y) ≤ cost (v 0) q/S.B r := by
      have := mul_nonneg (by positivity : 0 ≤ 1+D) hy
      linarith only [g',hk',this,hK₀,hy]
    have h₄ := mul_le_mul_of_nonneg_right h₃ hB.le
    have e₁ : P₀*d/S.B r^2*S.B r = P₀*d/S.B r := by field_simp
    rw [sub_mul,e₁,div_mul_cancel₀ _ hB.ne'] at h₄
    have h₅ : (C+2+D)*(K+y)*S.B r ≤ max (C*A) (C+2+D)*(K+y)*S.B r := by
      gcongr
      exact le_max_right _ _
    change P₀*d/S.B r-_ ≤ _
    linarith only [h₄,h₅]
  calc _ ≤ P.real (⋃ k, E k) := measureReal_mono incl (measure_ne_top _ _)
    _ ≤ ∑' k : ℤ, C*Real.exp (-(y+1/C*|(k:ℝ)| * K)) := by
        refine ENNReal.toReal_le_of_le_ofReal
          (tsum_nonneg fun _ => by positivity) ?_
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs₃]
        refine (measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_)
        rw [← ENNReal.ofReal_toReal (measure_ne_top P (E k))]
        exact ENNReal.ofReal_le_ofReal (hE k)
    _ = C*∑' k : ℤ, Real.exp (-(y+1/C*|(k:ℝ)| * K)) := tsum_mul_left
    _ ≤ C*(A*Real.exp (-y)) := mul_le_mul_of_nonneg_left hs₂ hC.le
    _ = C*A*Real.exp (-y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
/-- `either_end` for all layers in a window. -/
theorem either_layers (h : Dual.Standing S v) (hT : TiltAt P f S v)
    (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    {D P₀ : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P₀) :
    ∃ r₀ : ℝ, S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → ∃ C : ℝ, 0 < C ∧
        ∀ K e z y : ℝ, 1 ≤ K → 0 ≤ y →
          P.real {w | ¬ ∀ (a b : Layer) (q : History),
            IsLayer none a → IsLayer none b → e ≤ time a → time b ≤ e+K*r →
            q.Across (f w) none a b →
            (|(q.start:ℝ)-z| ≤ D*K*S.B r^2 ∨ |(q.finish:ℝ)-z| ≤ D*K*S.B r^2) →
              P₀*|(q.displacement:ℝ)|/S.B r-C*(K+y)*S.B r-2*|v 0| * (K*r) ≤ cost (v 0) q} ≤
                C*Real.exp (-y) := by

  obtain ⟨r₀,hr₀,hp'⟩ := either_end h hT reg hD hP
  refine ⟨r₀,hr₀,fun r hr => ?_⟩
  obtain ⟨C,hC,hp⟩ := hp' r hr
  have hS := h.physical
  refine ⟨2*C,by positivity,?_⟩
  intro K e z y hK hy
  have hK₀ : 0 < K := by linarith only [hK]
  have ht : 0 < r := (lt_of_lt_of_le one_pos hS.t₀_ge).trans_le (hr₀.trans hr)
  have hB := hS.pos r ht
  have hKr := mul_pos hK₀ ht
  have h₁ := hp (2*K) e z y (by linarith only [hK]) hy
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (h₁.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) (Real.exp_pos _).le))
  filter_upwards [reg] with w hw hbad hn
  refine hbad fun a b q ha hb hae hbe hq he => ?_
  have hab : time a ≤ time b := by
    have := hq.1.2.2.1
    rw [hq.2.1,hq.2.2] at this
    exact layer_mono this
  have ea : time (before e) = e := rfl
  have eb : time (before (e+2*K*r)) = e+2*K*r := rfl
  obtain ⟨o,ho,ho₁,ho₂,ho₃⟩ := prolong hw ha hb (.inl rfl) (.inl rfl) (before_le hae)
    (le_before (t := e+2*K*r) (by linarith only [hbe,hKr])) hq (v 0)
  have hW : 0 ≤ D*K*S.B r^2 := by positivity
  have g := hn o ho (by
    rw [ho₁,ho₂]
    exact he.imp (fun h => h.trans (by linarith only [hW])) fun h =>
      h.trans (by linarith only [hW]))
  have hod : o.displacement = q.displacement := by simp only [History.displacement,ho₁,ho₂]
  rw [hod] at g
  rw [ea,eb] at ho₃
  have h₂ : |v 0| * ((time a-e)+(e+2*K*r-time b)) ≤ 2*|v 0| * (K*r) := by
    have := mul_le_mul_of_nonneg_left
      (show (time a-e)+(e+2*K*r-time b) ≤ 2*(K*r) by linarith only [hab]) (abs_nonneg (v 0))
    linarith only [this]
  have h₃ : C*(2*K+y)*S.B r ≤ 2*C*(K+y)*S.B r := by
    refine mul_le_mul_of_nonneg_right ?_ hB.le
    have := mul_nonneg hC.le hy
    linarith only [this]
  linarith only [g,ho₃,h₂,h₃]

end TetrominoDeposition.Sh.Crossing.Slab
