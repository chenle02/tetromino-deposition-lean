/-
Le Chen. The bias at two durations. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JoinDeficitJunction
public import TetrominoDeposition.Cell.JoinDeficitScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace JoinDeficit

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}
  {g : ℝ → ℝ} {h : TailParameters} {T d s L : Time}
  {a u ν e θ C J A B D S X η q : ℝ}

lemma film {c : ℝ} (hα : 0 < (α:ℝ)) (hc : MarkedClocks α ρ frames flags)
    (ha : 0 < a) (hc' : 0 < c) :
    let g := velocity ρ frames (marks ∘ flags)
    leftRate g a < (α:ℝ) →
    (∀ d ∈ Ioc (0:ℝ) 1, leftRate g a+c*d^2 ≤ leftRate g (a+d)) →
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ᶠ H : ℕ in atTop,
      ∀ᶠ X : ℝ in atTop, ∀ T L : Time, (T:ℝ) = X → (L:ℝ) = (2-η)*X →
        ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
          let h := powers H K ζ
          K ∈ usable ρ frames flags h a (momentOrder H) →
          ∀ u : ℝ, |u| < a →
            let F := scoreFromZero frames (marks ∘ flags) .output u 0
            let D := fun t : Time => (t:ℝ)*g u - ∫ f, F t f ∂ρ
            2*D T ≤ D L + heightScale h g a u T 1/20 := by
  intro g he hf
  obtain ⟨J,hJ,hj⟩ := junction.{0}
  obtain ⟨θ,hθ,hθ',h₁⟩ := small_slack hJ
  obtain ⟨C,hC,hext⟩ := freshExtension α hα ρ hc a c ha hc' he hf
  obtain ⟨η,hη,hη',h₂⟩ := small_fraction hC
  obtain ⟨D,hD,hf'⟩ := hext η θ hη (by linarith) hθ
  obtain ⟨B,hB,hb⟩ := scoreDeficit.{0} α hα a ha.le
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [hj,hf',budget hD] with H h₃ h₄ h₅
  let δ := 1/(H:ℝ)^4
  have hd : 0 < δ := by
    have hpos : 0 < (H:ℝ) := by linarith only [h₅.1]
    unfold δ; positivity
  filter_upwards [h₄,eventually_ge_atTop (4:ℝ),eventually_ge_atTop (1/η),
    eventually_ge_atTop (200*(96*Real.exp 1*(1+a))),
    (tendsto_rpow_atTop (half_pos hd)).eventually_ge_atTop (40*B*logFactor (δ/2))]
    with X hX ht ht' ht'' hcut
  intro T L hT hL K ζ hK hz hz' h hu u hw F E
  subst X
  have hp : 1 ≤ (T:ℝ) := by linarith
  have hP : h.Valid := powers_valid h₅.1 hK hz hz'
  have hv := cell_convex hc
  have hy := cell_even hc
  let S := heightScale h g a u T 1
  have hs : 1 ≤ S := (scale_solution hP hv hy hw hp le_rfl).1
  have hm : 0 ≤ E T ∧ E T ≤ B*biasScale T := (hb Film ρ frames flags hc u hw.le 0 T).2
  by_cases hsize : S ≤ (T:ℝ)^((1:ℝ)/2+δ)
  · obtain ⟨d,s,hds,rfl,hdt,hh,hh'⟩ := divide hη hη' ht' hL
    let ν := leftRate g u
    have hn : ∀ w, g u+ν*(w-u) ≤ g w := fun w => by
      unfold ν; linarith only [left_support hv u w]
    have ho : Relevant h g a u T 1 :=
      ⟨hw,hsize,le_rfl,Real.one_le_rpow hp (mul_nonneg (by norm_num) hP.hδ.le)⟩
    obtain ⟨V,hV,hv',hv''⟩ := hX T d s rfl hds hh K ζ hK hz hz' hu u ν ho hn
    obtain ⟨hl,hi,U,hU,hu',hu''⟩ := h₃ α hα Film ρ frames flags hc a K ζ hK hz hz'
      hu u ν hw hn T d hp hdt
    obtain ⟨hx,hx'⟩ := drift ht (slope_bound hc hw ht'') hs
    have hk := short hP (delta_small h₅.1) hv hy hw hh' hp hη hη' hh hC h₂
    have h₆ : 0 ≤ (T:ℝ)^(-3:ℝ) := by positivity
    refine join (ν:=ν) hc hθ h₁ (by linarith only [hx,hθ'])
      (by linarith only [h₆,hθ]) hds (zero_le_one.trans hs) hx' hk _ U V hi hU hV hu'
      (hv'.trans ?_) _ hl.integral_eq hm.1 hu'' hv''
    exact (mul_le_mul_of_nonneg_right h₅.2 (zero_le_one.trans hs)).trans_eq (by ring)
  have hlow : 0 ≤ E L := (hb Film ρ frames flags hc u hw.le 0 L).2.1
  have hlarge := large_height hd hB hp hcut (lt_of_not_ge hsize)
  exact (mul_le_mul_of_nonneg_left hm.2 (by norm_num : (0:ℝ) ≤ 2)).trans
    (hlarge.trans (le_add_of_nonneg_left hlow))

end JoinDeficit

end TetrominoDeposition.Cell
