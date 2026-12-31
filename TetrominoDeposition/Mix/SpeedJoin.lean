/-
Le Chen. `UniformJoinDeficit` from `UniformJunction` and `UniformExtension`. Book,
L:power-join-deficit.
-/
module

public import TetrominoDeposition.Mix.SpeedTarget
public import TetrominoDeposition.Mix.SpeedModel
public import TetrominoDeposition.Cell.JoinDeficitFilm
public import TetrominoDeposition.Ages.SpeedInputSpread

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell.Chord Graphical

universe v

/-- The comparison on the model space, integrated. -/
lemma join_film (X : Diagram Film) {θ J B Z W T d u ν p : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1/8) (hh : θ*(1+2*J) ≤ 1/200) (hp : d + p = T)
    (hZ : 0 ≤ Z) (hB : B ≤ Z/200) (hm : 0 ≤ deficit X T u)
    (hg : IdentDistrib (X.score d T u 0) (X.score 0 T u 0) X.law X.law)
    (U V : Film → ℝ) (hj : Integrable U X.law) (hk : Integrable V X.law)
    (hj' : (∫ f, U f ∂X.law) ≤ J*Z) (hk' : (∫ f, V f ∂X.law) ≤ Z/200)
    (hu : ∀ᵐ f ∂X.law, 0 ≤ U f ∧ (∃ x p, Split X u d T x p f) ∧
      ∀ x p, Split X u d T x p f → p ≤ X.score d T u 0 f ∧
        Z/2*(|(x:ℝ)-ν*T|/W) ≤ U f + X.score 0 d u x f - d*X.speed u)
    (hv : ∀ᵐ f ∂X.law, 0 ≤ V f ∧ ∀ x : ℤ, X.score 0 d u x f + p*X.speed u ≤
      X.mean T u + B + θ*Z*(1+|(x:ℝ)-ν*T|/W) + V f) :
    2*deficit X T u ≤ deficit X (d+T) u + Z/20 := by
  have hi (a s : ℝ) : Integrable (X.score a s u 0) X.law :=
    SpeedInputProof.score_int X a s u 0
  refine Cell.JoinDeficit.finish (r := 1-0-2*θ) (by linarith) (by linarith) hZ hm ?_
  refine Cell.JoinDeficit.integrate (e := 0) (hi 0 (d+T)) (hi d T) hj hk hg.integral_eq hj' hk'
    hθ hh hZ (by rw [zero_mul]; positivity) hB ?_
  filter_upwards [hu,hv] with f hf hf'
  obtain ⟨x,q,hq⟩ := hf.2.1
  obtain ⟨hg',hj''⟩ := hf.2.2 x q hq
  have h := Cell.JoinDeficit.absorb (e := 0) (s := p) hθ (by linarith) hq.2 hg' hj''
    (by simpa using hf'.2 x)
  rw [hp] at h
  exact h

theorem join_of_junction (hj : UniformJunction.{0}) (he : UniformExtension) :
    UniformJoinDeficit.{v} := by
  intro b hb
  obtain ⟨J,hJ,H₁,hj⟩ := hj
  obtain ⟨θ,hθ,hθ',h₁⟩ := Cell.JoinDeficit.small_slack hJ
  obtain ⟨C,hC,he⟩ := he b hb
  obtain ⟨η,hη,hη',h₂⟩ := Cell.JoinDeficit.small_fraction hC
  obtain ⟨D,hD,H₂,he⟩ := he η θ hη (by linarith) hθ
  obtain ⟨H₃,h₅⟩ := eventually_atTop.mp (Cell.JoinDeficit.budget hD)
  obtain ⟨B,hB,hdef⟩ := deficit_bounds.{0} b hb
  refine ⟨η,hη,hη',max H₁ (max H₂ H₃),fun H hH => ?_⟩
  replace hj := hj H ((le_max_left _ _).trans hH)
  obtain ⟨T₁,hT₁,he⟩ := he H (((le_max_left _ _).trans (le_max_right _ _)).trans hH)
  replace h₅ := h₅ H (((le_max_right _ _).trans (le_max_right _ _)).trans hH)
  let δ := 1/(H:ℝ)^4
  have hd : 0 < δ := by
    have hpos : 0 < (H:ℝ) := by linarith only [h₅.1]
    unfold δ; positivity
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (half_pos hd)).eventually_ge_atTop (40*B*logFactor (δ/2)))
  refine ⟨max T₁ (max T₂ (1/η)),hT₁.trans (le_max_left _ _),?_⟩
  intro S _ X₀ a ha₀ T hT K ζ hz hz' h hK₀ u hw
  obtain ⟨X,hN,hM,hs,hl⟩ := film_copy X₀
  have ha := (margin_copy hs).mp ha₀
  have hK := usable_copy hs hl hK₀
  rw [deficit_copy hs hl, deficit_copy hs hl, ← hs]
  have ht₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have ht₂ := hT₂ T (((le_max_left _ _).trans (le_max_right _ _)).trans hT)
  have ht₃ : 1/η ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hp : 1 ≤ T := hT₁.trans ht₁
  have hT0 : 0 ≤ T := zero_le_one.trans hp
  have hP : h.Valid := powers_valid h₅.1 hK.1 hz hz'
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  have hy := fun x => (hsym x).1
  let Z := heightScale h X.speed a u T 1
  have hZ : 1 ≤ Z := (scale_solution hP hv hy hw hp le_rfl).1
  have hZ0 := zero_le_one.trans hZ
  have hub : |u| ≤ b := hw.le.trans ha.2.1
  have hm := hdef Film X T u hub
  have hηT : η*T ≤ T := mul_le_of_le_one_left hT0 (by linarith)
  have hsum : (2-η)*T = (T-η*T)+T := by ring
  by_cases hsize : Z ≤ T^((1:ℝ)/2+δ)
  · let ν := leftRate X.speed u
    have hn : ∀ w, X.speed u+ν*(w-u) ≤ X.speed w := fun w => by
      have := left_support hv u w
      unfold ν; linarith only [this]
    have ho : Relevant h X.speed a u T 1 :=
      ⟨hw,hsize,le_rfl,Real.one_le_rpow hp (mul_nonneg (by norm_num) hP.hδ.le)⟩
    obtain ⟨V,hV,hv',hv''⟩ := he X a hN hM ha T ht₁ K ζ hz hz' hK u ν ho hn
    obtain ⟨hl',U,hU,hu',hu''⟩ := hj Film X a K ζ hz hz' hK u ν hw hn T (T-η*T) hp
      (by linarith) (sub_le_self _ (by positivity))
    have hk := Cell.JoinDeficit.short (s := ⟨η*T,by positivity⟩) (T := ⟨T,hT0⟩) hP
      (delta_small h₅.1) hv hy hw (show 1 ≤ η*T from
        ((div_le_iff₀ hη).mp ht₃).trans_eq (mul_comm _ _)) hp hη hη' rfl hC h₂
    rw [hsum]
    refine join_film X hθ hθ' h₁ (sub_add_cancel _ _) hZ0 hk (hm.1 hT0) hl' U V
      hU hV hu' (hv'.trans ?_) hu'' hv''
    exact (mul_le_mul_of_nonneg_right h₅.2 hZ0).trans_eq (by ring)
  · have hlow := (hdef Film X ((2-η)*T) u hub).1 (mul_nonneg (by linarith) hT0)
    have hb2 : √(T*Real.log (2+T)) ≤ Cell.biasScale ⟨T,hT0⟩ :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (show T ≤ 1+T by linarith)
        (Real.log_nonneg (by linarith)))
    have hlarge := Cell.JoinDeficit.large_height (T := ⟨T,hT0⟩) hd hB hp ht₂ (lt_of_not_ge hsize)
    have := (hm.2 hp).trans (mul_le_mul_of_nonneg_left hb2 hB.le)
    linarith

end TetrominoDeposition.Mix
