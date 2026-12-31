/-
Le Chen. `UniformChord`, P:power-chord, from `UniformMeanTail` and `UniformBias`. Book, proof
of P:power-chord.
-/
module

public import TetrominoDeposition.Mix.SpeedSize
public import TetrominoDeposition.Mix.ChordTarget
public import TetrominoDeposition.Cell.RateCrossing

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

universe v

/-- The chord gives an endpoint a with a margin, and the number b depends on z and ω only. -/
theorem chord_margin (z ω : ℝ) (hz : 0 < z) (hω : 0 < ω) (hω' : ω < 1) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      X.speed z - X.speed 0 ≤ (1 - ω) * z → ∃ a : ℝ, Margin X b a ∧ ω * z / 4 < a := by
  let G := 1 + 8 * (Real.exp 1 + 1)
  let B := z + 2 * G / ω + 1
  have hG : 0 < G := by positivity
  have hB : 0 < B := by positivity
  have hGω : 0 < 2 * G / ω := by positivity
  let b := max (max B (4 / (ω * z))) (6 * (B + 1) / ω)
  have hb1 : B ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have hb2 : 4 / (ω * z) ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hb3 : 6 * (B + 1) / ω ≤ b := le_max_right _ _
  refine ⟨b,le_trans (by linarith) hb1,fun S _ X hc => ?_⟩
  obtain ⟨hv,-,hs,h0⟩ := sticky_speed X
  obtain ⟨a,⟨ha,ha'⟩,hr,hm⟩ := rate_crossing (A := 1) (B := B) hv
    (fun u => by
      have h1 := hv.2 (mem_univ u) (mem_univ (-u)) (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      simp only [smul_eq_mul, mul_neg, add_neg_cancel, (hs u).1] at h1
      linarith)
    (fun u => by simpa using (hs u).2) one_pos hz hω hω' (by simpa using hc)
    (by linarith)
    (by
      have : 1 * ω * B = ω * z + 2 * G + ω := by
        simp only [B]
        field_simp
      rw [this]
      have := mul_pos hω hz
      linarith)
  refine ⟨a,⟨?_,ha'.le.trans hb1,by linarith,fun d hd => ?_⟩,ha⟩
  · refine (inv_anti₀ (by positivity) hb2).trans ?_
    rw [inv_div]
    exact ha.le
  · refine le_trans (add_le_add_right ?_ _) (hm d hd)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg d)
    refine (inv_anti₀ (by positivity) hb3).trans_eq ?_
    rw [inv_div, one_mul]

/-- One H and one constant K are allowed for all diagrams with the margin b and for all
regularizations. -/
theorem uniform_multiplier (hm : UniformMeanTail.{v}) (hB : UniformBias.{v}) (b : ℝ)
    (hb : 1 ≤ b) : ∃ H : ℕ, 2040000 ≤ (H:ℝ) ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (a : ℝ), Margin X b a →
        ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → K ∈ Usable X (powers H K ζ) a (momentOrder H) := by
  obtain ⟨C,hC,H₁,hm⟩ := hm b hb
  obtain ⟨H₂,hB⟩ := hB b hb
  obtain ⟨H₃,hsm⟩ := eventually_atTop.mp (ChordSaving.small_factor hC)
  let H := max H₁ (max H₂ H₃)
  obtain ⟨hH,hκ⟩ := hsm H ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Y₁,_,hm⟩ := hm H (le_max_left _ _)
  obtain ⟨Y₂,_,hB⟩ := hB H ((le_max_left _ _).trans (le_max_right _ _))
  have hH' : 204000 ≤ (H:ℝ) := by linarith only [hH]
  have hv₀ : (powers H 1 1).Valid := powers_valid hH' le_rfl one_pos le_rfl
  have hq : 0 < momentOrder H := by
    have := (range_order hH le_rfl one_pos le_rfl).moment
    linarith only [this]
  obtain ⟨D,hD,hd⟩ := power_tail.{v} b hb (powers H 1 1).δ (momentOrder H) hv₀.hδ hq
  let Y := max 1 (max Y₁ Y₂)
  have hY : 1 ≤ Y := le_max_left _ _
  let E := (1:ℝ)/2+(powers H 1 1).δ
  have hE : 0 ≤ E := by unfold E; linarith only [hv₀.hδ]
  have hYE : 1 ≤ Y^E := Real.one_le_rpow hY hE
  refine ⟨H,hH,D*Y^E,one_le_mul_of_one_le_of_one_le hD hYE,?_⟩
  intro S _ X a ha ζ hz hz'
  have hh : (powers H 1 ζ).Valid := powers_valid hH' le_rfl hz hz'
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  have he := fun y => (hsym y).1
  have hab {w : ℝ} (hw : |w| < a) : |w| ≤ b := hw.le.trans ha.2.1
  refine usable_bounded (h := powers H 1 ζ) (Y := Y) hh hq
    (one_le_mul_of_one_le_of_one_le hD hYE) ?_ ?_
    (usable_exists hh hq hD fun s w y hs hw => hd S X s w y hs (hab hw))
  · intro s hs hy w hw y x hx
    have hs0 := zero_le_one.trans hs
    refine (hd S X s w y hs (hab hw) x hx).trans (Real.rpow_le_rpow (by positivity) ?_ hq.le)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs0 hy hE) (zero_le_one.trans hD)) hx.le
  · intro k hk s hs hy w hw y x hx
    have hP : (powers H k ζ).Valid := powers_valid hH' hk.1 hz hz'
    have hy₁ : Y₁ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
    have hy₂ : Y₂ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
    obtain ⟨_,_,htail⟩ := hm S X a ha s hy₁ k ζ hz hz' hk w hw
    have hbias := hB S X a ha s hy₂ k ζ hz hz' hk w hw
    have hlow : 0 ≤ deficit X s w :=
      sub_nonneg.mpr ((ScoreSupply.speed X w).1 s (zero_le_one.trans hs))
    have hε : (powers H k ζ).ε ≤ 1/2 := by linarith only [hP.room,hP.hδ]
    have hroot := (scale_solution hP hv he hw hs le_rfl).2
    rw [one_mul] at hroot
    rw [tail_site]
    refine ChordSaving.halve (envelope_controlled hP hv he hw hs) hε hroot.symm hq (hκ _ hε)
      (m := X.mean s w) ?_ htail hx
    rw [abs_sub_comm]
    change |deficit X s w| ≤ _
    rw [abs_of_nonneg hlow]
    exact hbias

/-- **P:power-chord, uniform in the fraction,** from the mean tail and the bias. -/
theorem chord_of_mean (hm : UniformMeanTail.{v}) (hB : UniformBias.{v}) : UniformChord.{v} := by
  intro z ω hz hω hω'
  obtain ⟨b,hb,hmar⟩ := chord_margin.{v} z ω hz hω hω'
  obtain ⟨H,hH,K,hK,hu⟩ := uniform_multiplier hm hB b hb
  have hq := (range_order hH le_rfl one_pos le_rfl).moment
  have hh : (powers H K 1).Valid :=
    powers_valid (by linarith only [hH]) hK one_pos le_rfl
  let δ := (powers H K 1).δ
  let τ := (powers H K 1).τ
  let ε := (powers H K 1).ε
  have hεδ : ε = δ/8 := rfl
  have hδ : δ ≤ 1/10000 := delta_small (by linarith only [hH])
  have hpos : 0 < ω*z/4 := by positivity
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
  intro S _ X hc s hs u hu' y F
  obtain ⟨a,ha,haz⟩ := hmar S X hc
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  have hev := fun y => (hsym y).1
  have hw₁ : |u| < a := by linarith only [hu',haz,hpos]
  have hi : Integrable F X.law :=
    (SpeedInputProof.score_int X 0 s u y).sub (integrable_const _)
  have hp' := zero_lt_one.trans_le hs
  suffices ht : ∀ x : ℝ, 0 < x → X.law.real {f | x < |F f|} ≤
      (D*(s^((1:ℝ)/2-δ)*(s+x)^ε)/x)^momentOrder H by
    obtain ⟨h1,h2⟩ := ChordSaving.moment hi hD hh.hε.le (by linarith only [hεδ,hδ'])
      (by linarith only [hδ]) hs hq ht
    exact fourth_norm hi.aestronglyMeasurable (by positivity) h1 h2
  intro x hx
  have hq0 : 0 < momentOrder H := zero_lt_one.trans_le (by linarith only [hq])
  have hlim : X.law.real {f | x < |F f|} ≤
      (envelope (powers H K 0) X.speed a u s x/x)^momentOrder H := by
    have hc : Continuous fun ζ : ℝ =>
        (envelope (powers H K ζ) X.speed a u s x/x)^momentOrder H := by
      refine Continuous.rpow_const ?_ (fun _ => Or.inr hq0.le)
      simp only [envelope,durationFactor,powers]
      fun_prop
    refine ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds :
      Tendsto _ (nhdsWithin (0:ℝ) (Ioi 0)) _) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with ζ hζ
    exact (hu S X a ha ζ hζ.1 hζ.2).2 s hs u hw₁ y x hx
  refine hlim.trans ?_
  have hed : e ≤ edgeDist a u := le_min he' ((min_le_right _ _).trans
    (by linarith only [hu',haz]))
  have hr : leftRate X.speed a ≤ 1 := ha.2.2.1.le
  have hwid : max 1 (width X.speed a s u x) ≤ 2/e*(s+x) := by
    refine max_le ?_ ((width_upper hv hev hw₁ hp' hx).trans ?_)
    · nlinarith only [h2e,hs,hx]
    · have h₃ : 2*leftRate X.speed a*s ≤ 2/e*s := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right zero_le_two hr).trans h2e) hp'.le
      have h₄ : 2*x/edgeDist a u ≤ 2/e*x := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) he hed
      linarith only [h₃,h₄]
  have henv : envelope (powers H K 0) X.speed a u s x ≤
      D*(s^((1:ℝ)/2-δ)*(s+x)^ε) := by
    have h₅ : (edgeDist a u)^(-τ) ≤ e^(-τ) :=
      Real.rpow_le_rpow_of_nonpos he hed (neg_nonpos.mpr hh.hτ.le)
    have h₆ : (max 1 (width X.speed a s u x))^ε ≤ (2/e)^ε*(s+x)^ε := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hwid hh.hε.le
    have h₇ : 0 ≤ (edgeDist a u)^(-τ) := Real.rpow_nonneg (he.trans_le hed).le _
    calc
      _ = K*s^((1:ℝ)/2-δ)*((edgeDist a u)^(-τ)*(max 1 (width X.speed a s u x))^ε) := by
        change K*(s^((1:ℝ)/2-δ)+0*s^((1:ℝ)/2+δ))*(edgeDist a u)^(-τ)*
          (max 1 (width X.speed a s u x))^ε = _
        ring
      _ ≤ K*s^((1:ℝ)/2-δ)*(e^(-τ)*((2/e)^ε*(s+x)^ε)) := by gcongr
      _ = _ := by unfold D; ring
  have hn : 0 ≤ envelope (powers H K 0) X.speed a u s x := by
    have := edge_pos hw₁
    simp only [envelope,durationFactor,powers]
    positivity
  exact Real.rpow_le_rpow (div_nonneg hn hx.le)
    (div_le_div_of_nonneg_right henv hx.le) hq0.le

end TetrominoDeposition.Mix
