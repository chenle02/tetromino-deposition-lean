/-
Le Chen. One strict chord gives a smaller fluctuation power. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.BiasBoundClosure
public import TetrominoDeposition.Cell.ChordSavingHalve
public import TetrominoDeposition.Cell.ChordSavingLeast
public import TetrominoDeposition.Cell.ChordSavingLimit
public import TetrominoDeposition.Cell.ChordSavingPower
public import TetrominoDeposition.Cell.MarginClosure
public import TetrominoDeposition.Cell.MeanTailClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace ChordSaving

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}

lemma small_factor {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ H : ℕ in atTop, 2040000 ≤ (H:ℝ) ∧
      ∀ ε : ℝ, ε ≤ 1/2 → C*(base H)^(-1+ε) ≤ 1/4 := by
  have high : ∀ᶠ H : ℕ in atTop, 2040000 ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [high,tendsto_natCast_atTop_atTop.eventually (base_eventually ((4*C)^2))]
    with H hH hb
  refine ⟨hH,fun ε he => ?_⟩
  have h₁ : 1 ≤ base H := (one_le_pow₀ (by linarith only [hC])).trans hb
  have hp := zero_lt_one.trans_le h₁
  have hs : 4*C ≤ √(base H) := Real.le_sqrt_of_sq_le hb
  have hr := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [he] : -1+ε ≤ -(1/2))
  rw [Real.rpow_neg hp.le,← Real.sqrt_eq_rpow] at hr
  have hq : 0 < √(base H) := Real.sqrt_pos.mpr hp
  refine (mul_le_mul_of_nonneg_left hr (by linarith only [hC])).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ hq]
  linarith only [hs]

/-- On one film law, bound the multiplier uniformly in the
regularization. -/
lemma multiplier (hα : 0 < (α:ℝ)) (hc : MarkedClocks α ρ frames flags) {a c : ℝ}
    (ha : 0 < a) (hc' : 0 < c)
    (h₁ : leftRate (velocity ρ frames (marks ∘ flags)) a < (α:ℝ))
    (h₂ : ∀ d ∈ Ioc (0:ℝ) 1, leftRate (velocity ρ frames (marks ∘ flags)) a+c*d^2 ≤
      leftRate (velocity ρ frames (marks ∘ flags)) (a+d)) :
    ∃ H : ℕ, 2040000 ≤ (H:ℝ) ∧ ∃ K : ℝ, 1 ≤ K ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
      K ∈ usable ρ frames flags (powers H K ζ) a (momentOrder H) := by
  obtain ⟨C,hC,hm⟩ := meanTail.{0} α hα a c ha hc'
  obtain ⟨H,hM,hB,hH,hκ⟩ := (hm.and ((biasBound.{0} α hα a c ha hc').and (small_factor hC))).exists
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hM.and hB)
  refine ⟨H,hH,?_⟩
  have hH' : 204000 ≤ (H:ℝ) := by linarith only [hH]
  have hv₀ : (powers H 1 1).Valid := powers_valid hH' le_rfl one_pos le_rfl
  have hq : 0 < momentOrder H := by
    have := (range_order hH le_rfl one_pos le_rfl).moment
    linarith only [this]
  obtain ⟨D,hD,hd⟩ := score_power_tail hc hα ha hv₀.hδ hq
  obtain ⟨_,_,hb⟩ := scoreDeficit.{0} α hα a ha.le
  let X := max 1 Y
  have hX : 1 ≤ X := le_max_left _ _
  refine ⟨max 1 (D*longScale (powers H 1 1).δ X),le_max_left _ _,fun ζ hz hz' => ?_⟩
  have hh : (powers H 1 ζ).Valid := powers_valid hH' le_rfl hz hz'
  have hv := cell_convex hc
  have he := cell_even hc
  refine bounded (h := powers H 1 ζ) (Y := X) hh hq (le_max_left _ _) ?_ ?_
    (usable_nonempty hc hα hh ha hq)
  · intro t ht hy w hw z x hx
    refine (hd t ht w hw z x hx).trans (Real.rpow_le_rpow ?_ ?_ hq.le)
    · exact div_nonneg (mul_nonneg hD.le (Real.rpow_nonneg t.coe_nonneg _)) hx.le
    · refine div_le_div_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hx.le
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.coe_nonneg hy
        (by linarith only [hv₀.hδ])) hD.le
  · intro k hk t ht hy w hw z x hx
    have hP : (powers H k ζ).Valid := powers_valid hH' hk.1 hz hz'
    have ht' : Y ≤ (t:ℝ) := (le_max_right _ _).trans hy
    obtain ⟨hi,_,_,htail⟩ := (hY t ht').1 t rfl Film ρ frames flags hc h₁ h₂ k ζ hk.1 hz hz' hk w hw
    have hbias := (hY t ht').2 t rfl Film ρ frames flags hc h₁ h₂ k ζ hk.1 hz hz' hk w hw
    have hlow := (hb Film ρ frames flags hc w hw.le 0 t).2.1
    have hε : (powers H k ζ).ε ≤ 1/2 := by linarith only [hP.room,hP.hδ]
    have hroot := (scale_solution hP hv he hw ht le_rfl).2
    rw [one_mul] at hroot
    have hs := same_score (cell_inputs hc) .output w t z
    have hset : MeasurableSet {y : ℝ | x < |y-(t:ℝ)*velocity ρ frames (marks ∘ flags) w|} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hs' := congrArg ENNReal.toReal (hs.measure_mem_eq hset)
    refine (le_of_eq hs').trans ?_
    refine halve (envelope_controlled hP hv he hw ht) hε hroot.symm hq (hκ _ hε)
      (m := ∫ f, scoreFromZero frames (marks ∘ flags) .output w 0 t f ∂ρ) ?_ htail hx
    rw [abs_sub_comm,abs_of_nonneg hlow]
    exact hbias

lemma film (hα : 0 < (α:ℝ)) (hc : MarkedClocks α ρ frames flags) {z ω : ℝ}
    (hz : 0 < z) (hw : 0 < ω) (hw' : ω < 1)
    (hg : velocity ρ frames (marks ∘ flags) z - velocity ρ frames (marks ∘ flags) 0 ≤
      (α:ℝ)*(1-ω)*z) :
    ∃ γ C : ℝ, 0 < γ ∧ γ < 1/2 ∧ 0 < C ∧
      ∀ t : Time, 1 ≤ (t:ℝ) → ∀ u : ℝ, |u| ≤ ω*z/8 → ∀ y : ℤ,
        let X := scoreError ρ frames flags t u y
        Integrable (fun x => (X x)^4) ρ ∧ (∫ x, (X x)^4 ∂ρ) ≤ (C*(t:ℝ)^(1/2-γ))^4 := by
  set g := velocity ρ frames (marks ∘ flags) with hgd
  have h₀ : 0 ≤ g 0 := zero_le_one.trans (speed_bounds (cell_inputs hc) .output 0).1
  have hp : 0 < (α:ℝ)*ω := mul_pos hα hw
  let B := z+1+2*g 0/((α:ℝ)*ω)
  have hB : 0 < B := by unfold B; positivity
  have hB' : 2*g 0 < (α:ℝ)*ω*B := by
    have he : (α:ℝ)*ω*B = (α:ℝ)*ω*(z+1)+2*g 0 := by unfold B; field_simp
    rw [he]
    exact lt_add_of_pos_left _ (by positivity)
  have hzB : z < B := by
    have := div_nonneg (mul_nonneg zero_le_two h₀) hp.le
    unfold B; linarith only [this]
  obtain ⟨a,ha,h₁,h₂⟩ := chordMargin.{0} α hα Film ρ frames flags hc z ω B hz hw hw' hg hzB hB'
  have hpos : 0 < ω*z/4 := by positivity
  have ha' : 0 < a := hpos.trans ha.1
  have h₁' : leftRate g a < (α:ℝ) := h₁.trans_lt
    (mul_lt_of_lt_one_right hα (by linarith only [hw]))
  obtain ⟨H,hH,K,hK,hu⟩ := multiplier hα hc ha' (by positivity) h₁' h₂
  have hq := (range_order hH le_rfl one_pos le_rfl).moment
  have hh : (powers H K 1).Valid :=
    powers_valid (by linarith only [hH]) hK one_pos le_rfl
  let δ := (powers H K 1).δ
  let τ := (powers H K 1).τ
  let ε := (powers H K 1).ε
  have hεδ : ε = δ/8 := rfl
  have hδ : δ ≤ 1/10000 := delta_small (by linarith only [hH])
  let e := min 1 (ω*z/8)
  have he : 0 < e := lt_min one_pos (by positivity)
  have he' : e ≤ 1 := min_le_left _ _
  let D := K*e^(-τ)*(2/e)^ε
  have hτ : 1 ≤ e^(-τ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he' (neg_nonpos.mpr hh.hτ.le)
  have h2e : 2 ≤ 2/e := by rw [le_div_iff₀ he]; linarith only [he']
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hτ)
    (Real.one_le_rpow (by linarith only [h2e]) hh.hε.le)
  have hδ' : 0 < δ := hh.hδ
  refine ⟨δ-ε,2*(2*D)^2,by linarith only [hεδ,hδ'],by linarith only [hεδ,hδ',hδ],
    by positivity,?_⟩
  intro t ht u hu' y X
  have hw₁ : |u| < a := by linarith only [hu',ha.1,hpos]
  have hi : Integrable X ρ :=
    (Competition.score_int hc t y u).sub (integrable_const _)
  refine moment hi hD hh.hε.le (by linarith only [hεδ,hδ']) (by linarith only [hδ]) ht hq ?_
  intro x hx
  have hp' := zero_lt_one.trans_le ht
  refine (limit (zero_lt_one.trans_le (by linarith only [hq])) hu ht hw₁ hx).trans ?_
  have hed : e ≤ edgeDist a u := le_min he' ((min_le_right _ _).trans
    (by linarith only [hu',ha.1]))
  have hr : leftRate g a ≤ 1 := h₁'.le.trans α.2.2
  have hwid : max 1 (width g a t u x) ≤ 2/e*((t:ℝ)+x) := by
    refine max_le ?_ ((width_upper (cell_convex hc) (cell_even hc) hw₁ hp' hx).trans ?_)
    · nlinarith only [h2e,ht,hx]
    · have h₃ : 2*leftRate g a*t ≤ 2/e*t := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right zero_le_two hr).trans h2e) hp'.le
      have h₄ : 2*x/edgeDist a u ≤ 2/e*x := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) he hed
      linarith only [h₃,h₄]
  have henv : envelope (powers H K 0) g a u t x ≤ D*((t:ℝ)^((1:ℝ)/2-δ)*((t:ℝ)+x)^ε) := by
    have h₅ : (edgeDist a u)^(-τ) ≤ e^(-τ) :=
      Real.rpow_le_rpow_of_nonpos he hed (neg_nonpos.mpr hh.hτ.le)
    have h₆ : (max 1 (width g a t u x))^ε ≤ (2/e)^ε*((t:ℝ)+x)^ε := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hwid hh.hε.le
    have h₇ : 0 ≤ (edgeDist a u)^(-τ) := Real.rpow_nonneg (he.trans_le hed).le _
    calc
      _ = K*(t:ℝ)^((1:ℝ)/2-δ)*((edgeDist a u)^(-τ)*(max 1 (width g a t u x))^ε) := by
        change K*((t:ℝ)^((1:ℝ)/2-δ)+0*(t:ℝ)^((1:ℝ)/2+δ))*(edgeDist a u)^(-τ)*
          (max 1 (width g a t u x))^ε = _
        ring
      _ ≤ K*(t:ℝ)^((1:ℝ)/2-δ)*(e^(-τ)*((2/e)^ε*((t:ℝ)+x)^ε)) := by gcongr
      _ = _ := by unfold D; ring
  have hn : 0 ≤ envelope (powers H K 0) g a u t x := by
    have := edge_pos hw₁
    simp only [envelope,durationFactor,powers]
    positivity
  exact Real.rpow_le_rpow (div_nonneg hn hx.le)
    (div_le_div_of_nonneg_right henv hx.le) (by linarith only [hq])

end ChordSaving

end TetrominoDeposition.Cell
