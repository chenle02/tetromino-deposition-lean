/-
Le Chen. P:sh-chord. Combine the two error estimates at a maximizing junction. Book,
Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Centring.Fresh
public import TetrominoDeposition.Sh.Centring.Junction
public import TetrominoDeposition.Cell.JoinDeficitTime
public import TetrominoDeposition.Cell.JoinDeficitIntegrate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Centring.Deficit

open Graphical Cell MarkReplace
open Cell.Chord (TailParameters powers momentOrder heightScale leftRate left_support Relevant
  logFactor powers_valid delta_small)

open Cell.JoinDeficit

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {μ : Measure Mark}
  {g : ℝ → ℝ} {h : TailParameters} {T d s : Time}
  {a u o ν e θ C J B S X η : ℝ}

lemma slope_bound (hc : Inputs μ ρ frames labels) (hu : |u| < a)
    (hx : 200*(96*Real.exp 1*(1+(|o|+a))) ≤ X) :
    200*velocity ρ frames labels (o+u) ≤ X := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (speed_bounds hc .output (o+u)).2 (by norm_num)) (le_trans ?_ hx)
  have h₀ : |o+u| ≤ |o|+a := (abs_add_le _ _).trans (add_le_add_right hu.le _)
  gcongr

lemma short (hh : h.Valid) (hd : h.δ ≤ 1/10000) (hv : ConvexOn ℝ univ g)
    (hu : |u| < a) (hs : 1 ≤ (s:ℝ))
    (ht : 1 ≤ (T:ℝ)) (hη : 0 < η) (h₁ : η ≤ 1/2)
    (hx : (s:ℝ) = η*T) (hc : 1 ≤ C) (hk : C*η^((1:ℝ)/4) ≤ 1/200) :
    C*heightScale h g a u s 1 ≤ heightScale h g a u T 1 / 200 := by
  have hp := zero_lt_one.trans_le ht
  have hst : (s:ℝ) ≤ T := hx.trans_le
    (mul_le_of_le_one_left hp.le (by linarith))
  have hy := (Slope.envelope_ratios hh hv hu hs le_rfl hst).2.1
  rw [hx,mul_div_cancel_right₀ _ hp.ne'] at hy
  have hR := hy.trans (Real.rpow_le_rpow_of_exponent_ge hη (by linarith)
    (show (1:ℝ)/4 ≤ 1/2-h.δ by linarith))
  have hS := zero_lt_one.trans_le (Slope.scale_solution hh hv hu ht le_rfl).1
  have hz := mul_le_mul_of_nonneg_left ((div_le_iff₀ hS).mp hR) (zero_le_one.trans hc)
  rw [← hx] at hz
  linarith only [hz,mul_le_mul_of_nonneg_right hk hS.le]

lemma join {v : ℝ} (hc : Inputs μ ρ frames labels)
    (hθ : 0 < θ) (hh : θ*(1+2*J) ≤ 1/200)
    (hr : 1/2 ≤ 1-e-2*θ) (hr' : 1-e-2*θ ≤ 1)
    (ht : d+s = T) (hs : 0 ≤ S)
    (he : e*((T:ℝ)*v) ≤ S/200) (hb : B ≤ S/200)
    (G U V : Film → ℝ)
    (hi : Integrable G ρ) (hj : Integrable U ρ) (hk : Integrable V ρ)
    (hj' : (∫ f, U f ∂ρ) ≤ J*S) (hk' : (∫ f, V f ∂ρ) ≤ S/200) (W : ℝ) :
    let F := scoreFromZero frames labels .output u
    let m := ∫ f, F 0 T f ∂ρ
    (∫ f, G f ∂ρ) = m → 0 ≤ (T:ℝ)*v - m →
    (∀ᵐ f ∂ρ, 0 ≤ U f ∧
      (∃ x p, optimalSplit (frames f) (labels f) u d T x p) ∧
      ∀ x p, optimalSplit (frames f) (labels f) u d T x p →
        p ≤ G f ∧ S/2*(|(x:ℝ)-ν*T|/W) ≤ U f+F x d f-(d:ℝ)*v) →
    (∀ᵐ f ∂ρ, 0 ≤ V f ∧ ∀ x : ℤ,
      (1-e)*(F x d f+(s:ℝ)*v) ≤ m+B+θ*S*(1+|(x:ℝ)-ν*T|/W)+V f) →
    2*((T:ℝ)*v-m) ≤ ((d+T:Time):ℝ)*v - (∫ f, F 0 (d+T) f ∂ρ) + S/20 := by
  intro F m hg hm hu hv
  rw [NNReal.coe_add]
  refine finish hr hr' hs hm ?_
  refine integrate (d:=(d:ℝ)) (lineScore_mean hc 0 (initialWindow (d+T)) .output u).1
    hi hj hk hg hj' hk' hθ hh hs he hb ?_
  filter_upwards [hu,hv] with f hf hf'
  obtain ⟨x,p,hp⟩ := hf.2.1
  obtain ⟨hg',hj''⟩ := hf.2.2 x p hp
  have heq : F 0 (d+T) f = F x d f+p := hp.2
  have h := absorb hθ (by linarith only [hr] : 0 ≤ 1-e-2*θ) heq hg' hj'' (hf'.2 x)
  rw [show (d:ℝ)+s = T by rw [← NNReal.coe_add,ht]] at h
  exact h

lemma film [IsProbabilityMeasure μ] (iteration : MarkStripIteration.{0}) {κ c : ℝ}
    (hμ : 0 < chordClock μ) (hc : Inputs μ ρ frames labels)
    (ha : 0 < a) (hc' : 0 < c) (hκ : κ < chordClock μ) :
    let g := centred (velocity ρ frames labels) o
    Margin g a κ c →
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ᶠ H : ℕ in atTop,
      ∀ᶠ X : ℝ in atTop, ∀ T L : Time, (T:ℝ) = X → (L:ℝ) = (2-η)*X →
        ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
          let h := powers H K ζ
          K ∈ markUsable ρ frames labels o h a (momentOrder H) →
          ∀ u : ℝ, |u| < a →
            let F := scoreFromZero frames labels .output (o+u) 0
            let D := fun t : Time => (t:ℝ)*g u - ∫ f, F t f ∂ρ
            2*D T ≤ D L + heightScale h g a u T 1/20 := by
  intro g hmargin
  obtain ⟨J,hJ,hj⟩ := Split.junction.{0}
  obtain ⟨θ,hθ,hθ',h₁⟩ := small_slack hJ
  obtain ⟨C,hC,hext⟩ := Extension.fresh iteration μ hμ ρ hc o a κ c ha hc' hκ hmargin
  obtain ⟨η,hη,hη',h₂⟩ := small_fraction hC
  obtain ⟨D,hD,hf'⟩ := hext η θ hη (by linarith) hθ
  obtain ⟨B,_,_,hB,_,_,hb⟩ := comparison.{0} hμ (U:=|o|+a) (by positivity)
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [hj,hf',budget hD] with H h₃ h₄ h₅
  let δ := 1/(H:ℝ)^4
  have hd : 0 < δ := by
    have hpos : 0 < (H:ℝ) := by linarith only [h₅.1]
    unfold δ; positivity
  filter_upwards [h₄,eventually_ge_atTop (4:ℝ),eventually_ge_atTop (1/η),
    eventually_ge_atTop (200*(96*Real.exp 1*(1+(|o|+a)))),
    (tendsto_rpow_atTop (half_pos hd)).eventually_ge_atTop (40*B*logFactor (δ/2))]
    with X hX ht ht' ht'' hcut
  intro T L hT hL K ζ hK hz hz' h hu u hw F E
  subst X
  have hp : 1 ≤ (T:ℝ) := by linarith
  have hP : h.Valid := powers_valid h₅.1 hK hz hz'
  have hv : ConvexOn ℝ univ g := Track.convex (speed_convex hc .output) o
  have h₀ : |o+u| ≤ |o|+a := (abs_add_le _ _).trans (add_le_add_right hw.le _)
  let S := heightScale h g a u T 1
  have hs : 1 ≤ S := (Slope.scale_solution hP hv hw hp le_rfl).1
  have hb₀ := hb Film ρ frames labels hc (o+u) h₀ 0
  have hm : 0 ≤ E T ∧ E T ≤ B*biasScale T := ⟨(hb₀ T).2.1,(hb₀ T).2.2.1⟩
  by_cases hsize : S ≤ (T:ℝ)^((1:ℝ)/2+δ)
  · obtain ⟨d,s,hds,rfl,hdt,hh,hh'⟩ := divide hη hη' ht' hL
    let ν := leftRate g u
    have hn : ∀ w, g u+ν*(w-u) ≤ g w := fun w => by
      unfold ν; linarith only [left_support hv u w]
    have ho : Relevant h g a u T 1 :=
      ⟨hw,hsize,le_rfl,Real.one_le_rpow hp (mul_nonneg (by norm_num) hP.hδ.le)⟩
    obtain ⟨V,hV,hv',hv''⟩ := hX T d s rfl hds hh K ζ hK hz hz' hu u ν ho hn
    obtain ⟨hl,hi,U,hU,hu',hu''⟩ := h₃ μ Film ρ frames labels hc o a K ζ hK hz hz'
      hu u ν hw hn T d hp hdt
    obtain ⟨hx,hx'⟩ := drift ht (slope_bound (o:=o) hc hw ht'') hs
    have hk := short hP (delta_small h₅.1) hv hw hh' hp hη hη' hh hC h₂
    have h₆ : 0 ≤ (T:ℝ)^(-3:ℝ) := by positivity
    refine join (u:=o+u) (v:=g u) (ν:=ν) hc hθ h₁ (by linarith only [hx,hθ'])
      (by linarith only [h₆,hθ]) hds (zero_le_one.trans hs) hx' hk _ U V hi hU hV hu'
      (hv'.trans ?_) _ hl.integral_eq hm.1 hu'' hv''
    exact (mul_le_mul_of_nonneg_right h₅.2 (zero_le_one.trans hs)).trans_eq (by ring)
  have hlow : 0 ≤ E L := (hb₀ L).2.1
  have hlarge := large_height hd hB hp hcut (lt_of_not_ge hsize)
  exact (mul_le_mul_of_nonneg_left hm.2 (by norm_num : (0:ℝ) ≤ 2)).trans
    (hlarge.trans (le_add_of_nonneg_left hlow))

end TetrominoDeposition.Sh.Link.Centring.Deficit
