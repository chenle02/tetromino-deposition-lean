/-
Le Chen. The exponential moment of one interval over all starts in a wide bin. Book,
Chapter 16 (E:tt-mgf-mean).
-/
module

public import TetrominoDeposition.Shells.Tilted.OneInterval
public import TetrominoDeposition.Shells.Tilted.MeanLipschitz

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Topology

namespace TetrominoDeposition.Shells.Tilted

open Graphical (Counts Time)
open Variables (Scales)
open Diameter

universe u

/-- The upper tail of one interval beyond a fixed level, from E:tt-compact. -/
theorem interval_tail {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales} {v : ℝ → ℝ}
    (hS : S.Physical v) (hF : Cell.FixedTailBounds.{u} α v S.B) {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ K r₀ : ℝ, 0 < K ∧ S.t₀ ≤ r₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
        ∀ (m l : ℕ) (r p lam U a z y : ℝ), 1 ≤ l → l ≤ m → r₀ ≤ r → |p| ≤ P₀ → 0 ≤ lam →
          lam ≤ 1 → U ≤ 2*l*S.B r^2 → 0 ≤ y →
          (P.prod P).real {w | Over (v 0) (p/S.B r) (lam/S.B r) (m*S.B r) U a (l*r) z (K+y)
            (Prod.map (Cell.stored N M) (Cell.stored N M) w)} ≤ K*Real.exp (-(m*y/K)) := by
  obtain ⟨K,r₀,hK,hr₀,h⟩ := free_upper.{u} hα hS hF (D := 2) (by norm_num)
    (P₀ := P₀+1) (by linarith)
  refine ⟨K,r₀,hK,hr₀,?_⟩
  intro Ω _ P _ N M hm m l r p lam U a z y hl hlm hr hp hl₀ hl₁ hU hy
  have hr' : 0 < r := hS.t₀_pos.trans_le (hr₀.trans hr)
  have hB := hS.pos r hr'
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hlm' : (l:ℝ) ≤ m := by exact_mod_cast hlm
  have hm₀ : (0:ℝ) < m := by linarith
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (h Ω P N M hm l r a z (m*y/K) hl' hr (by positivity))
  rintro w ⟨q,hq,hs,hu⟩ hgood
  have hz : |(q.start:ℝ)-z| ≤ 2*l*S.W r := by
    change _ ≤ 2*(l:ℝ)*S.B r^2
    rw [abs_le]
    constructor <;> nlinarith [hs.1,hs.2,sq_nonneg (S.B r)]
  have key : ∀ σ : ℝ, |σ| ≤ 1 → σ*q.displacement = lam*|(q.displacement:ℝ)| → False := by
    intro σ hσ he
    have h₁ := hgood q hq hz (p+σ) ((abs_add_le _ _).trans (add_le_add hp hσ))
    have h₂ : 0 ≤ |(q.displacement:ℝ)|/S.W r := div_nonneg (abs_nonneg _) (hS.W_pos hr').le
    have h₃ : (p/S.B r*q.displacement+lam/S.B r*|(q.displacement:ℝ)|-q.cost (v 0))/(m*S.B r) =
        ((p+σ)*q.displacement/S.W r-q.cost (v 0)/S.B r)/m := by
      change _ = ((p+σ)*q.displacement/S.B r^2-_)/m
      rw [add_mul,he]
      field_simp
    rw [h₃,lt_div_iff₀ hm₀] at hu
    have h₄ : K*(l+m*y/K) = K*l+m*y := by field_simp
    rw [h₄] at h₁
    nlinarith
  rcases le_total 0 (q.displacement:ℝ) with hn | hn
  · exact key lam (by rwa [abs_of_nonneg hl₀]) (by rw [abs_of_nonneg hn])
  · exact key (-lam) (by rwa [abs_neg,abs_of_nonneg hl₀]) (by rw [abs_of_nonpos hn]; ring)

lemma TiltBins.mono {Ω : Type*} [MeasurableSpace Ω] {A G G' w s l b U t : ℝ} {P : Measure Ω}
    {f : Ω → Cell.AxisZ} (h : TiltBins A G w s l b U t P f) (hG : G ≤ G') :
    TiltBins A G' w s l b U t P f := fun a z => by
  obtain ⟨Z,h₁,h₂,h₃,h₄,h₅⟩ := h a z
  exact ⟨Z,h₁,h₂,h₃,h₄.trans hG,h₅⟩

/-- The errors which vanish as m grows. -/
lemma small_errors {C c ν δ K η q : ℝ} (hc : 0 < c) (hν : 0 < ν) (hC : 0 < C)
    (hδ : 0 < δ) (hK : 0 < K) (hη : 0 < η) (hq : 0 < q) (A : ℝ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 ≤ η*m ∧ 4*A*K ≤ m ∧
      ⌈η*m⌉₊*(C*Real.exp (-(c*(⌈η*m⌉₊:ℝ)^ν))) ≤ q ∧ C*(m:ℝ)^(-δ)/η^2 ≤ q ∧
        K*Real.exp (-(m/(2*K))) ≤ q := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hηm : Tendsto (fun m : ℕ => η*m) atTop atTop := hm.const_mul_atTop hη
  obtain ⟨D,hD,hD'⟩ := power_exp hc hν
  have h₁ : Tendsto (fun m : ℕ => C*D/(η*m)^2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp hηm).const_div_atTop _
  have h₂ : Tendsto (fun m : ℕ => C*(m:ℝ)^(-δ)/η^2) atTop (𝓝 0) := by
    have := (((tendsto_rpow_neg_atTop hδ).comp hm).const_mul C).div_const (η^2)
    simpa using this
  have h₃ : Tendsto (fun m : ℕ => K*Real.exp (-(m/(2*K)))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hm.atTop_div_const (by positivity : 0 < 2*K))).const_mul K
    simpa using this
  obtain ⟨m₀,h⟩ := eventually_atTop.mp ((hηm.eventually_ge_atTop 1).and
    ((hm.eventually_ge_atTop (4*A*K)).and ((h₁.eventually_le_const hq).and
      ((h₂.eventually_le_const hq).and (h₃.eventually_le_const hq)))))
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := h m hm
  refine ⟨a₁,a₂,le_trans ?_ a₃,a₄,a₅⟩
  set x : ℝ := (⌈η*m⌉₊:ℝ)
  have hx : η*m ≤ x := Nat.le_ceil _
  have hx₁ : 1 ≤ x := a₁.trans hx
  have h₄ := hD' x hx₁
  rw [le_div_iff₀ (by positivity)]
  calc x*(C*Real.exp (-(c*x^ν)))*(η*m)^2 ≤ x*(C*Real.exp (-(c*x^ν)))*x^2 := by gcongr
    _ = C*(x^3*Real.exp (-(c*x^ν))) := by ring
    _ ≤ C*D := mul_le_mul_of_nonneg_left h₄ hC.le

/-- E:tt-mgf-mean. The constant L does not depend on A, η, λ. The number m of intervals is
large before their duration r. -/
theorem bin_moment (joins : Ring.Joins.{u}) {α : unitInterval} (hα : 0 < (α:ℝ)) {S : Scales}
    {v : ℝ → ℝ} (hv : Cell.CommonVelocityOn.{u} α v) (hS : S.Physical v)
    (hF : Cell.FixedTailBounds.{u} α v S.B) (hd : Ring.Join.Directions.{u} α (v 0) S.B)
    {P₀ : ℝ} (hP : 0 ≤ P₀) :
    ∃ L : ℝ, 0 < L ∧ ∀ η lam A : ℝ, 0 < η → η ≤ 1/4 → 0 ≤ lam → lam ≤ 1 → 0 < A →
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 ≤ η*m ∧ ∃ r₁ : ℝ, S.t₀ ≤ r₁ ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
          ∀ (r : Time) (p : ℝ), r₁ ≤ r → |p| ≤ P₀ →
            TiltBins A (2*Real.exp (A*(meanAt P N M S v m r p+L*(η+lam)))) (v 0)
              (p/S.B r) (lam/S.B r) (m*S.B r) (η*m*S.B r^2) ((m-⌈η*m⌉₊:ℕ)*r) (P.prod P)
              (Prod.map (Cell.stored N M) (Cell.stored N M)) := by
  obtain ⟨C₁,c,ν,r₁,hC₁,hc,hν,hj⟩ := long_join.{u} axisShift joins hα (ratios hS) hv hd
    (D := 2) (by norm_num)
  obtain ⟨C₂,r₂,hC₂,hr₂,hmean⟩ := mean_bounds.{u} hα hS hF hP
  obtain ⟨C₃,δ,hC₃,hδ,hcheb⟩ := mean_close.{u} joins hα hv hS hF hd (P₀+1)
  obtain ⟨K,r₄,hK,hr₄,htail⟩ := interval_tail.{u} hα hS hF hP
  obtain ⟨r₅,hr₅,hbig⟩ := large_scale hS 1
  let C₄ := 2*(P₀+1)+C₁
  have hC₄ : 0 < C₄ := by positivity
  refine ⟨C₂+2*C₄+1,by positivity,fun η lam A hη hη' hl₀ hl₁ hA => ?_⟩
  let G := Real.exp (A*(K+1))
  let H := (1-Real.exp (-A))⁻¹
  have hH : 0 < H := by
    have : Real.exp (-A) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact inv_pos.mpr (by linarith)
  let q := Real.exp (-(A*C₂))/(G*(3+H))
  have hq : 0 < q := by positivity
  obtain ⟨m₀,hm₀⟩ := small_errors (C := max C₁ C₃) hc hν (lt_max_of_lt_left hC₁) hδ hK hη hq A
  refine ⟨m₀,fun m hm => ?_⟩
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := hm₀ m hm
  refine ⟨e₁,?_⟩
  have hm₁ : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    rw [this,Nat.cast_zero,mul_zero] at e₁
    linarith
  have hm' : (0:ℝ) < m := by exact_mod_cast hm₁
  obtain ⟨r₃,hcheb⟩ := hcheb m hm₁
  let R := max (max (max r₁ r₂) (max r₃ r₄)) r₅
  refine ⟨R,hr₅.trans (le_max_right _ _),?_⟩
  intro Ω _ P _ N M hk r p hr hp
  have k₁ : r₁ ≤ r := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr
  have k₂ : r₂ ≤ r := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr
  have k₃ : r₃ ≤ r := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hr
  have k₄ : r₄ ≤ r := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hr
  have hB : 1 ≤ S.B r := hbig r ((le_max_right _ _).trans hr)
  have hB₀ : 0 < S.B r := by linarith
  obtain ⟨-,hb,hlip⟩ := hmean Ω P N M hk m r p hm₁ k₂ hp
  set g := ⌈η*m⌉₊
  have hg₀ : η*m ≤ g := Nat.le_ceil _
  have hg₁ : (g:ℝ) ≤ 2*(η*m) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ η*m)
    change (g:ℝ) < _ at this
    linarith
  have hg : 1 ≤ g := by exact_mod_cast e₁.trans hg₀
  have hg₂ : (g:ℝ) ≤ m/2 := hg₁.trans (by nlinarith)
  have hgm : g ≤ m := by
    have : (g:ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hl' : ((m-g:ℕ):ℝ) = m-g := Nat.cast_sub hgm
  have hl : 1 ≤ m-g := by
    have : (0:ℝ) < ((m-g:ℕ):ℝ) := by rw [hl']; linarith
    exact_mod_cast this
  let a₀ := meanAt P N M S v m r p
  let b₀ := a₀+(C₂*lam+2*C₄*η+η)
  have hU₁ : η*m*S.B r^2 ≤ g*S.B r^2 := mul_le_mul_of_nonneg_right hg₀ (sq_nonneg _)
  have hU₂ : η*m*S.B r^2 ≤ 2*(m-g:ℕ)*S.B r^2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [hl']
    linarith
  have hsum : max C₁ C₃*(m:ℝ)^(-δ)/η^2 ≤ q := e₄
  have hdev : ∀ s : ℝ, |s| = lam → P.real {ω | S.B r*(m*b₀-C₄*g) <
      excess N M v ((p+s)/S.B r) (m*r) ω} ≤ q := fun s hs => by
    have h₁ := hlip s (hs.trans_le hl₁)
    rw [hs] at h₁
    have h₂ := hcheb Ω P N M hk r (p+s) η k₃
      ((abs_add_le _ _).trans (add_le_add hp (hs.trans_le hl₁))) hη
    refine (measureReal_mono fun ω hω => ?_).trans (h₂.trans (le_trans ?_ hsum))
    · have hω' : S.B r*(m*b₀-C₄*g) < excess N M v ((p+s)/S.B r) (m*r) ω := hω
      refine lt_of_le_of_lt ?_ hω'
      have h₃ : m*(meanAt P N M S v m r (p+s)+η) ≤ m*b₀-C₄*g := by
        have h₄ := mul_le_mul_of_nonneg_left h₁ hm'.le
        have h₅ := mul_le_mul_of_nonneg_left hg₁ hC₄.le
        have h₆ : m*b₀ = m*(a₀+C₂*lam)+C₄*(2*(η*m))+m*η := by
          simp only [b₀]
          ring
        rw [h₆,mul_add]
        linarith
      calc _ = S.B r*(m*(meanAt P N M S v m r (p+s)+η)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ hB₀.le
    · gcongr
      exact le_max_right _ _
  have hE : ∀ a z : ℝ, (P.prod P).real {w | Over (v 0) (p/S.B r) (lam/S.B r) (m*S.B r)
      (η*m*S.B r^2) a ((m-g:ℕ)*r) z b₀ (Prod.map (Cell.stored N M) (Cell.stored N M) w)} ≤ 3*q :=
    fun a z => by
      have h₁ := interval_over hα hk (hj Ω P N M hk) hg (Nat.add_sub_cancel' hgm) hp hl₀ hl₁ k₁ hB
        hU₁ a z b₀
      have h₂ := hdev lam (abs_of_nonneg hl₀)
      have h₃ := hdev (-lam) (by rw [abs_neg,abs_of_nonneg hl₀])
      rw [← sub_eq_add_neg] at h₃
      have h₄ : g*(C₁*Real.exp (-(c*(g:ℝ)^ν))) ≤ q := by
        refine le_trans ?_ e₃
        gcongr
        exact le_max_left _ _
      linarith
  let C₅ := K*Real.exp (-(m/(2*K)))
  have hC₅ : 0 < C₅ := by positivity
  have hT : ∀ a z : ℝ, ∀ n : ℕ, (P.prod P).real {w | Over (v 0) (p/S.B r) (lam/S.B r) (m*S.B r)
      (η*m*S.B r^2) a ((m-g:ℕ)*r) z (K+(n+1))
        (Prod.map (Cell.stored N M) (Cell.stored N M) w)} ≤ C₅*Real.exp (-(2*A*(n+1))) :=
    fun a z n => by
      refine (htail Ω P N M hk m (m-g) r p lam _ a z (n+1) hl (Nat.sub_le _ _) k₄ hp hl₀ hl₁ hU₂
        (by positivity)).trans ?_
      rw [mul_assoc,← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le
      have h₁ : 2*A ≤ m/(2*K) := by rw [le_div_iff₀ (by positivity)]; linarith
      have h₂ : m*((n:ℝ)+1)/K = m/(2*K)*(n+1)+m/(2*K)*(n+1) := by
        field_simp
        ring
      have h₃ : (1:ℝ) ≤ n+1 := by linarith [n.cast_nonneg (α := ℝ)]
      have h₄ : 0 < m/(2*K) := by positivity
      have h₅ := mul_le_mul_of_nonneg_right h₁ (by linarith : (0:ℝ) ≤ n+1)
      have h₆ := mul_le_mul_of_nonneg_left h₃ h₄.le
      rw [h₂]
      linarith
  have hf := (Cell.stored_meas hk).prodMap (Cell.stored_meas hk)
  have hreg := (lineInput.{u}.2.2 α hα Ω P N M hk).mono fun _ k => k.1
  refine (tiltBins_of_tail hf hreg hA hC₅ (by positivity) hE hT).mono ?_
  have h₁ : G*(3*q+C₅*H) ≤ Real.exp (A*b₀) := by
    have h₂ : 3*q+C₅*H ≤ q*(3+H) := by
      have := mul_le_mul_of_nonneg_right e₅ hH.le
      linarith
    refine (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans ?_
    have h₃ : G*(q*(3+H)) = Real.exp (-(A*C₂)) := by
      have hG : 0 < G := Real.exp_pos _
      have h₇ : 0 < 3+H := by linarith
      simp only [q]
      rw [← mul_assoc,mul_comm G,mul_assoc,div_mul_cancel₀ _ (mul_pos hG h₇).ne']
    rw [h₃]
    refine Real.exp_le_exp.mpr ?_
    have h₄ := (abs_le.mp hb).1
    have h₅ : 0 ≤ C₂*lam+2*C₄*η+η := by positivity
    have h₆ : -C₂ ≤ b₀ := by simp only [b₀,a₀]; linarith
    nlinarith
  have h₂ : Real.exp (A*b₀) ≤ Real.exp (A*(meanAt P N M S v m r p+(C₂+2*C₄+1)*(η+lam))) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hA.le)
    have h₃ : 0 ≤ C₂*η+(2*C₄+1)*lam := by positivity
    simp only [b₀,a₀]
    linarith
  linarith

end TetrominoDeposition.Shells.Tilted
