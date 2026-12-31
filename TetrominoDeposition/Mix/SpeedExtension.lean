/-
Le Chen. `UniformExtension` from `UniformMeanTail` and `UniformGrid`. Book, E:power-extension
and Step 3 of L:power-join-deficit.
-/
module

public import TetrominoDeposition.Mix.SpeedFresh

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Cell.FreshExtension Graphical

variable {X : Diagram Film}

/-- One connection over fresh clocks, as the input of `fresh_cost`. -/
lemma fresh_loss (hN : X.N = frames) (hB : X.B = flags) {f : Film} {x y : ℤ}
    {a d s u C q ε T Z : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hf : readyFilm f)
    (hz : ∀ᵐ z ∂X.law, readyFilm z)
    (ha : ∀ᵐ z ∂X.law, readyFilm (attachFilm (X.physical d) f z))
    (hC : 1 ≤ C) (hT : 1 ≤ T) (hZ : 0 < Z) (he : ε ≤ 1/2) (hq : 8000 ≤ q)
    (hl : tiltLoss X.speed a s ((x:ℝ)-y) u ≤ Z)
    (hb : ∀ k : ℝ, 1 ≤ k → k ≤ T^(3/1000 : ℝ) →
      let E := unjoined X 0 s x y (bestValue X.speed a s ((x:ℝ)-y) - C*(k*Z))
      NullMeasurableSet E X.law ∧ X.law.real E ≤ C*(C*k^(-1+ε))^q + T^(-10*q)) :
    LossTail X.law (fun z => X.score 0 (d+s) u y (attachFilm (X.physical d) f z))
      (X.score 0 d u x f + s*X.speed u) ((2*C)^4*C*Z) (T^(3/1000 : ℝ)/(2*C)^4) := by
  intro k hk hk'
  have hc : 1 ≤ (2*C)^4 := one_le_pow₀ (by linarith)
  have hc0 := zero_lt_one.trans_le hc
  have hk₀ : 1 ≤ k := by linarith only [start_large,hk]
  let l := (2*C)^4*k
  have hl1 : (2*C)^4 ≤ l := le_mul_of_one_le_right hc0.le hk₀
  have hl2 : l ≤ T^(3/1000 : ℝ) := by
    have := (le_div_iff₀ hc0).mp hk'
    simp only [l]; linarith
  have hl3 : k ≤ l := le_mul_of_one_le_left (by linarith) hc
  obtain ⟨hm,hp⟩ := hb l (hc.trans hl1) hl2
  refine ⟨_,hm,(hp.trans (fresh_decay hC hT he hq hl1 hl2)).trans
    (Real.rpow_le_rpow_of_nonpos (by linarith) hl3 (by norm_num)),?_⟩
  filter_upwards [hz,ha] with z hz' ha'
  intro h
  obtain ⟨p,hp,hr⟩ := not_not.mp h
  have hh := fresh_append (u := u) hN hB hd hs hf hz' ha' hp
  unfold tiltLoss objective at hl
  have h1 : Z ≤ C*(l*Z) := by
    have h2 : 1 ≤ C*l := one_le_mul_of_one_le_of_one_le hC (hc.trans hl1)
    nlinarith [mul_le_mul_of_nonneg_right h2 hZ.le]
  have h3 : 55*k*((2*C)^4*C*Z) = 55*(C*(l*Z)) := by simp only [l]; ring
  rw [h3]
  linarith only [hl,hr,hh,h1,hZ]

theorem extension_of_grid (hm : UniformMeanTail.{0}) (hG : UniformGrid.{0}) :
    UniformExtension := by
  intro b hb
  have hb0 := zero_lt_one.trans_le hb
  obtain ⟨M,hM,H₁,hm⟩ := hm b hb
  obtain ⟨C,hC,hG⟩ := hG b hb
  have hC0 := zero_lt_one.trans_le hC
  have hst : 0 < start := by linarith only [start_large]
  let c := (2*C)^4
  have hc : 1 ≤ c := one_le_pow₀ (by linarith)
  have hc0 := zero_lt_one.trans_le hc
  refine ⟨220*start*(c*C),?_,?_⟩
  · have h1 : 1 ≤ c*C := one_le_mul_of_one_le_of_one_le hc hC
    nlinarith [start_large]
  intro η θ hη hη' hθ
  obtain ⟨H₂,hG⟩ := hG η hη hη'
  let R := 1+C/η
  let D := 4*budget M R (θ/4)
  refine ⟨max 1 D,le_max_left _ _,max H₁ (max H₂ 204000),fun H hH => ?_⟩
  obtain ⟨T₁,hT₁,hm⟩ := hm H ((le_max_left _ _).trans hH)
  obtain ⟨T₂,_,hG⟩ := hG H (((le_max_left _ _).trans (le_max_right _ _)).trans hH)
  have hH' : 204000 ≤ (H:ℝ) := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hH
  have hq : 8000 ≤ momentOrder H :=
    (by norm_num : (8000:ℝ) ≤ 204000).trans (high_power hH' (j:=10) (by decide))
  obtain ⟨T₃,hT₃⟩ := eventually_atTop.mp (tp_grows (by norm_num : (0:ℝ) < 3) (start*c))
  refine ⟨max T₁ (max T₂ (max T₃ (1/η))),hT₁.trans (le_max_left _ _),?_⟩
  intro X a hN hB ha T hT K ζ hz hz' h hK u ν hw hn Z W
  have ht₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have ht₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have ht₃ := hT₃ T ((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hT)
  have ht₄ : 1/η ≤ T := (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans hT
  have ht : 1 ≤ T := hT₁.trans ht₁
  have hT0 := zero_le_one.trans ht
  let s := η*T
  let d := T-s
  have hs : 1 ≤ s := by
    have := (div_le_iff₀ hη).mp ht₄
    simp only [s]; linarith
  have hs0 := zero_le_one.trans hs
  have hd : 0 ≤ d := sub_nonneg.mpr (mul_le_of_le_one_left hT0 hη')
  have hds : d+s = T := sub_add_cancel _ _
  have hP : h.Valid := powers_valid hH' hK.1 hz hz'
  have he : h.ε ≤ 1/2 := by linarith only [hP.room,hP.hδ]
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  have hev := fun y => (hsym y).1
  have hZ (t : ℝ) (h' : 1 ≤ t) : 0 < Z t :=
    zero_lt_one.trans_le (scale_solution hP hv hev hw.1 h' le_rfl).1
  have hW : 0 < W := scale_width_pos hP hv hev hw.1 ht le_rfl
  obtain ⟨h4,h5,_⟩ := hm Film X a ha T ht₁ K ζ hz hz' hK u hw.1
  obtain ⟨hi4,hb4⟩ := fourth_back h4 h5
  obtain ⟨z₀,hy⟩ := hG Film X a ha T ht₂ K ζ hz hz' hK u ν hw hn
  let y := fun j : ℤ => z₀+j*⌈widthScale h X.speed a u s 1/4⌉
  let m := X.mean T u
  have hcl : MarkedClocks X.α X.law frames flags := by
    have := X.clocks
    rwa [hN,hB] at this
  let F := fun (i : ℤ) (p : Film × Film) => X.score 0 T u (y i) (stitch (X.physical d) p)
  have hlaw (i : ℤ) : IdentDistrib (F i) (X.score 0 T u 0) (X.law.prod X.law) X.law :=
    (ramp_pull (attach_mp hcl (X.physical d))
      (X.score_integrable Speed.lineInput 0 T u (y i)).aemeasurable).trans
        (X.score_law Speed.lineInput 0 T u (y i))
  have hFi (i : ℤ) : Integrable (F i) (X.law.prod X.law) := (hlaw i).integrable_iff.mpr
    (X.score_integrable Speed.lineInput 0 T u 0)
  have hl4 (i : ℤ) := (hlaw i).comp (show Measurable (fun x : ℝ => (x-m)^4) by fun_prop)
  have e4 (i : ℤ) : (fun p => (|F i p-m|-0)^4) = (fun x : ℝ => (x-m)^4) ∘ F i := by
    funext p
    simp only [sub_zero,comp_apply]
    exact Even.pow_abs (by decide) _
  obtain ⟨V,hV,hV1,hV2⟩ := allowance (P := X.law) (m := 0) (C := M) (A := base H)
    (show 0 < θ/4 by positivity) (hZ T ht) R (fun i p => |F i p-m|)
    (fun i => ((hFi i).sub (integrable_const m)).abs)
    (fun i => by rw [e4 i]; exact (hl4 i).integrable_iff.mpr hi4)
    (fun i => by rw [e4 i]; exact (hl4 i).integral_eq.trans_le hb4)
  refine ⟨fun f => 4*V f,hV.const_mul 4,?_,?_⟩
  · rw [integral_const_mul]
    have hA : 0 ≤ (base H)⁻¹^4*Z T := by
      have := (hZ T ht).le
      positivity
    calc
      4*(∫ f, V f ∂X.law) ≤ 4*(budget M R (θ/4)*(base H)⁻¹^4*Z T) := by linarith only [hV1]
      _ = D*((base H)⁻¹^4*Z T) := by simp only [D]; ring
      _ ≤ max 1 D*((base H)⁻¹^4*Z T) := mul_le_mul_of_nonneg_right (le_max_right _ _) hA
      _ = _ := by ring
  have hr := film_ready hcl
  have hr' := Measure.ae_ae_of_ae_prod
    ((attach_mp hcl (X.physical d)).quasiMeasurePreserving.ae hr)
  filter_upwards [hV2,hr,hr',ae_all_iff.mpr (fun i => (hFi i).prod_right_ae)] with f h₁ h₂ h₃ h₆
  refine ⟨mul_nonneg (by norm_num) h₁.1,fun x => ?_⟩
  obtain ⟨i,hi,hl,hb'⟩ := hy x
  have hM' : 0 ≤ |(x:ℝ)-ν*T|/W := by positivity
  have hi' : 1+|(i:ℝ)| ≤ R*(1+|(x:ℝ)-ν*T|/W) := by
    simp only [R]
    linarith only [hi,hM']
  have hfar := h₁.2 i _ hM' hi'
  have hloss := fresh_loss (u := u) hN hB hd hs0 h₂ hr h₃ hC ht (hZ s hs) he hq hl hb'
  rw [hds] at hloss
  have hstart : start ≤ T^(3/1000 : ℝ)/c := (le_div_iff₀ hc0).mpr ht₃
  have hfin := fresh_cost m hloss (by have := hZ s hs; positivity) hstart (h₆ i)
  have e1 : (∫ z, |X.score 0 T u (y i) (attachFilm (X.physical d) f z)-m| ∂X.law) =
      ∫ z, |F i (f,z)-m| ∂X.law := rfl
  have hfin' : X.score 0 d u x f + s*X.speed u ≤ m + 220*start*(c*C*Z s) +
      4*∫ z, |F i (f,z)-m| ∂X.law := hfin
  change X.score 0 d u x f + s*X.speed u ≤ m + 220*start*(c*C)*Z s +
    θ*Z T*(1+|(x:ℝ)-ν*T|/W) + 4*V f
  linarith only [hfin',hfar]

end TetrominoDeposition.Mix
