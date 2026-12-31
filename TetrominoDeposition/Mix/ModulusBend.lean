/-
Le Chen. The speed modulus: from the power saving (F4) and the spatial
bound (F2), the derivative of the speed is Hölder near slope zero with constants common to all
fractions. This gives `UniformSpeedUpper`. The proof is that of `Ages/SpeedInputClosure.lean`,
on the sticky clock throughout. Book, Chapter 14, L:power-modulus.
-/
module

public import TetrominoDeposition.Mix.ModulusAges
public import TetrominoDeposition.Mix.ModulusTarget
public import TetrominoDeposition.Mix.LogTarget
public import TetrominoDeposition.Mix.PowerTarget
public import TetrominoDeposition.Mix.LocalMotion.Inputs
public import TetrominoDeposition.Ages.SpeedInputClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix

open Graphical Cell Ages Ages.SpeedInputProof

universe v

/-- The first absolute moment about the mean is at most twice the fourth norm about any value. -/
lemma fluct_of_norm {S : Type v} [MeasurableSpace S] (X : Diagram S) {s u m M : ℝ}
    (h : MemLp (fun ω => X.score 0 s u 0 ω - m) 4 X.law)
    (hM : (eLpNorm (fun ω => X.score 0 s u 0 ω - m) 4 X.law).toReal ≤ M) :
    X.fluct s u ≤ 2 * M := by
  have hi : Integrable (X.score 0 s u 0) X.law := score_int X 0 s u 0
  have hj : Integrable (fun ω => |X.score 0 s u 0 ω - m|) X.law :=
    (hi.sub (integrable_const m)).abs
  have h1 : MemLp (fun ω => X.score 0 s u 0 ω - m) 1 X.law := h.mono_exponent (by norm_num)
  have hF : ∫ ω, |X.score 0 s u 0 ω - m| ∂X.law ≤ M := by
    refine le_trans (le_of_eq ?_) ((ENNReal.toReal_mono h.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ENNReal) ≤ 4))).trans hM)
    rw [eLpNorm_one_eq_lintegral_eNorm,
      ← integral_norm_eq_lintegral_eNorm h1.aestronglyMeasurable]
    rfl
    exact h1.aestronglyMeasurable
  have hm : |m - X.mean s u| ≤ M := by
    have e : X.mean s u - m = ∫ ω, (X.score 0 s u 0 ω - m) ∂X.law := by
      rw [integral_sub hi (integrable_const m)]
      simp [Diagram.mean]
    rw [abs_sub_comm, e]
    exact (abs_integral_le_integral_abs).trans hF
  calc X.fluct s u ≤ ∫ ω, (|X.score 0 s u 0 ω - m| + |m - X.mean s u|) ∂X.law := by
        refine integral_mono (hi.sub (integrable_const _)).abs
          (hj.add (integrable_const _)) fun ω => ?_
        exact abs_sub_le _ m _
    _ = (∫ ω, |X.score 0 s u 0 ω - m| ∂X.law) + |m - X.mean s u| := by
        rw [integral_add hj (integrable_const _)]
        simp
    _ ≤ _ := by linarith

/-- The two notions of spread agree. -/
lemma spread_same {S : Type v} [MeasurableSpace S] (X : Diagram S) (s u : ℝ) (n : ℕ) :
    Mix.spread X s u n = SpeedInputProof.spread X s u n :=
  integral_congr_ae (Eventually.of_forall fun _ => abs_sub_comm _ _)

/-- The loss of eight logarithms is below the saving. -/
lemma clash_eight {ε δ c E Z : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/8) (hεδ : ε ≤ δ) (hc : 0 < c)
    (hE : 0 < E) (hZ : 0 < Z) : ∀ᶠ T : ℝ in atTop, ∀ J : ℝ, 0 ≤ J →
      J ≤ 2 * (Z * T^(1/2-δ)) + (⌊T^(1-3*ε/2)⌋₊:ℝ) * (E * T^(-((1-ε)/2))) →
      J * (1+J) * Real.log (2+T^(2/ε))^8 < c * ((⌊T^(1-3*ε/2)⌋₊:ℝ)-1) := by
  set K₁ := 2*Z+E with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  set Kl := ((2/ε+1)*(32/ε))^8 with hKl
  have hKl0 : 0 < Kl := by positivity
  filter_upwards [eventually_ge_atTop 3, ev_le 4 (a := 1-3*ε/2) (by linarith),
    ev_le (4*(K₁*(1+K₁)*Kl)/c) (a := ε/4) (by positivity)] with T h3 h4 hf J hJ0 hJ
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have up : ∀ {a b : ℝ}, a ≤ b → T^a ≤ T^b := fun h => Real.rpow_le_rpow_of_exponent_le hT1 h
  have mu : ∀ a b : ℝ, T^a * T^b = T^(a+b) := fun a b => (Real.rpow_add hT0 a b).symm
  have ps : ∀ a : ℝ, 0 < T^a := fun a => Real.rpow_pos_of_pos hT0 a
  have hn : (⌊T^(1-3*ε/2)⌋₊:ℝ) ≤ T^(1-3*ε/2) := Nat.floor_le (ps _).le
  have hn' : T^(1-3*ε/2) < (⌊T^(1-3*ε/2)⌋₊:ℝ) + 1 := Nat.lt_floor_add_one _
  set n : ℝ := (⌊T^(1-3*ε/2)⌋₊:ℝ)
  set P := T^(1/2-ε) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hT1 (by linarith)
  have hJP : J ≤ K₁ * P := by
    have a1 : T^(1/2-δ) ≤ P := up (by linarith)
    have a2 : n * T^(-((1-ε)/2)) ≤ P := by
      calc n * T^(-((1-ε)/2)) ≤ T^(1-3*ε/2) * T^(-((1-ε)/2)) :=
            mul_le_mul_of_nonneg_right hn (ps _).le
        _ = P := by rw [mu]; congr 1; ring
    refine hJ.trans ?_
    rw [hK₁]
    nlinarith
  have hJJ : J * (1+J) ≤ K₁*(1+K₁) * P^2 := by
    calc J * (1+J) ≤ (K₁*P) * (P + K₁*P) := by gcongr
      _ = _ := by ring
  have hlog : Real.log (2+T^(2/ε))^8 ≤ Kl * T^(ε/4) := by
    have b1 : 1 ≤ T^(2/ε) := Real.one_le_rpow hT1 (by positivity)
    have a1 : 2 + T^(2/ε) ≤ T^(2/ε+1) := by
      rw [Real.rpow_add hT0, Real.rpow_one]
      nlinarith
    have a2 := Real.log_le_log (by linarith) a1
    rw [Real.log_rpow hT0] at a2
    have a3 : 0 ≤ Real.log (2+T^(2/ε)) := Real.log_nonneg (by linarith)
    have a4 : Real.log T ≤ T^(ε/32)/(ε/32) := Real.log_le_rpow_div hT0.le (by positivity)
    calc Real.log (2+T^(2/ε))^8 ≤ ((2/ε+1) * (T^(ε/32)/(ε/32)))^8 := by
          refine pow_le_pow_left₀ a3 (a2.trans ?_) 8
          gcongr
      _ = Kl * (T^(ε/32))^8 := by rw [hKl]; field_simp
      _ = Kl * T^(ε/4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 2; push_cast; ring
  have hP2 : P^2 = T^(1-2*ε) := by rw [sq, hP, mu]; congr 1; ring
  have hf' : K₁*(1+K₁)*Kl ≤ c/4 * T^(ε/4) := by
    rw [div_le_iff₀ hc] at hf; linarith
  calc J * (1+J) * Real.log (2+T^(2/ε))^8 ≤ (K₁*(1+K₁) * P^2) * (Kl * T^(ε/4)) := by gcongr
    _ = (K₁*(1+K₁)*Kl) * (T^(1-2*ε) * T^(ε/4)) := by rw [hP2]; ring
    _ ≤ (c/4 * T^(ε/4)) * (T^(1-2*ε) * T^(ε/4)) :=
      mul_le_mul_of_nonneg_right hf' (mul_pos (ps _) (ps _)).le
    _ = c/4 * T^(1-3*ε/2) := by
      rw [show c/4 * T^(ε/4) * (T^(1-2*ε) * T^(ε/4)) = c/4 * (T^(ε/4) * (T^(1-2*ε) * T^(ε/4))) by
        ring, mu, mu]
      congr 2; ring
    _ < c * (n-1) := by nlinarith

/-- The second differences of the speed at small steps, on one band and for all fractions. -/
theorem uniform_bend (hs : UniformSaving.{v}) (hl : UniformLog.{v}) :
    ∃ B γ r₀ : ℝ, 0 < B ∧ 0 < γ ∧ 0 < r₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S),
      ∀ u : ℝ, |u| ≤ B → ∀ r : ℝ, 0 < r → r ≤ r₀ → bend X.speed r u ≤ r^γ * r := by
  obtain ⟨A, E, hA, hE, hage⟩ := uniformCellAges.{v} 27 (by norm_num)
  obtain ⟨U, δ, Z', hU, hδ, hδ1, hZ', hsave⟩ := hs
  obtain ⟨c, s₁, hc0, hs₁, hlog⟩ := hl
  set Z := 2 * Z' with hZd
  have hZ : 0 < Z := by positivity
  have hF : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t : ℝ), 1 ≤ t → ∀ b : ℝ,
      |b| ≤ U → X.fluct t b ≤ Z * t^(1/2-δ) := fun S _ X t ht b hb => by
    obtain ⟨h1,h2⟩ := hsave S X t ht b hb 0
    exact (fluct_of_norm X h1 h2).trans_eq (by rw [hZd]; ring)
  set M := min (1/4) U with hM
  have hM0 : 0 < M := lt_min (by norm_num) hU
  set ε := min δ (1/8) with hε
  have hε0 : 0 < ε := lt_min hδ (by norm_num)
  have hε1 : ε ≤ 1/8 := min_le_right _ _
  have hεδ : ε ≤ δ := min_le_left _ _
  obtain ⟨T₁, hT₁, hsc⟩ := scales (α := 1) (ε := ε) (δ := δ) (c := 1) (d₀ := c) (t₀ := s₁)
    (s₀ := 1) (A := A) (E := E) (Z := Z) (q := 1) (κ := M/2) one_pos le_rfl hε0 hε1 hεδ
    hδ1 one_pos hc0 hE hZ one_pos (by positivity)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (clash_eight hε0 hε1 hεδ hc0 hE hZ)
  set T₀ := max T₁ T₂ with hT₀d
  have hT₀ : 1 ≤ T₀ := hT₁.trans (le_max_left _ _)
  have hb : 0 < (1-ε)/2 := by linarith
  have hT00 : 0 < T₀ := by linarith
  refine ⟨M/2, ε/4/((1-ε)/2), T₀^(-((1-ε)/2)), by positivity, by positivity,
    Real.rpow_pos_of_pos hT00 _, fun Ω _ X u hu ρ hρ hρ1 => ?_⟩
  -- the age T that belongs to the step ρ
  obtain ⟨T, hT, hTρ⟩ : ∃ T : ℝ, T₀ ≤ T ∧ T^(-((1-ε)/2)) = ρ := by
    refine ⟨ρ^(-((1-ε)/2)⁻¹), ?_, ?_⟩
    · have h := Real.rpow_le_rpow_of_nonpos hρ hρ1 (z := -((1-ε)/2)⁻¹) (by
        rw [neg_nonpos]; positivity)
      rwa [← Real.rpow_mul hT00.le, neg_mul_neg, mul_inv_cancel₀ hb.ne', Real.rpow_one] at h
    · rw [← Real.rpow_mul hρ.le, neg_mul_neg, inv_mul_cancel₀ hb.ne', Real.rpow_one]
  have hT1 : 1 ≤ T := hT₀.trans hT
  have hT0 : 0 < T := by linarith
  have hm : ρ^(ε/4/((1-ε)/2)) = T^(-(ε/4)) := by
    rw [← hTρ, ← Real.rpow_mul hT0.le]
    have h1ε : 1-ε ≠ 0 := fun h => by linarith
    congr 1
    field_simp
  have k10 := hT₂ T ((le_max_right _ _).trans hT)
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, -⟩ := hsc T ((le_max_left _ _).trans hT)
  simp only [hTρ, div_one] at k3 k4 k6 k7 k9 k10
  rw [hm]
  by_contra hcon
  have hm0 : 0 < T^(-(ε/4)) := Real.rpow_pos_of_pos hT0 _
  have hlip := Speed.speedLipschitz.{v} Ω X
  obtain ⟨b, m, h1, h2, h3, h4⟩ := exists_cell (g := X.speed) hρ hm0
    (fun x => by
      have := (Speed.speed_convex X).2 (mem_univ (x+ρ)) (mem_univ (x-ρ))
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      simp only [smul_eq_mul] at this
      rw [show 1/2*(x+ρ) + 1/2*(x-ρ) = x by ring] at this
      simp only [bend]; linarith)
    (fun x => by
      have a1 := (abs_le.1 (hlip (x+ρ) x)).2
      have a2 := (abs_le.1 (hlip (x-ρ) x)).2
      rw [add_sub_cancel_left, abs_of_pos hρ] at a1
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hρ] at a2
      simp only [bend]; linarith) (not_le.1 hcon).le
  have hbM : |b| + 3*ρ ≤ M := by
    have := abs_sub_abs_le_abs_sub b u
    linarith
  set s := T^(2/ε) with hsdef
  set n := ⌊T^(1-3*ε/2)⌋₊ with hn
  have hd := hage Ω X b ρ m T hρ k4 (hbM.trans (min_le_left _ _)) h3 h4 hT1
    (k5.trans (by gcongr)) (k6.trans (by gcongr)) (s-T) (by linarith)
  rw [add_sub_cancel] at hd
  have hbU : |b| ≤ U := by
    have := min_le_right (1/4) U
    linarith
  have hs1 : 1 ≤ s := hT1.trans k1
  have hL := hF Ω X s hs1 b hbU
  have hL0 : 0 ≤ X.fluct s b := integral_nonneg fun _ => abs_nonneg _
  have hJ0 : 0 ≤ Mix.spread X s b n := integral_nonneg fun _ => abs_nonneg _
  have hJ : Mix.spread X s b n ≤ 2 * (Z * T^(1/2-δ)) + n * (E * ρ) := by
    rw [spread_same]
    refine (spread_le X s T b n).trans ?_
    have a2 := hF Ω X T hT1 b hbU
    have a3 : (n:ℝ) * X.ageDistance b s T ≤ n * (E * ρ) := by gcongr
    linarith
  have hlow := (hlog Ω X s b k3).2 n k8 (le_trans (by gcongr) k9)
  have hlg : 0 < Real.log (2+s) := Real.log_pos (by linarith)
  -- drop the term with the fraction
  have hq : 1 / Real.log (2+s)^4 ≤ logGain X.α s :=
    le_add_of_nonneg_left (div_nonneg X.pos.le hlg.le)
  have hn1 : (0:ℝ) ≤ (n:ℝ) - 1 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast k8
    linarith
  have h8 : c * ((n:ℝ)-1) ≤
      Mix.spread X s b n * (1 + Mix.spread X s b n) * Real.log (2+s)^8 := by
    have h9 : c * ((n:ℝ)-1) * (1 / Real.log (2+s)^4)^2 ≤
        Mix.spread X s b n * (1 + Mix.spread X s b n) := le_trans (by gcongr) hlow
    have e : (1 / Real.log (2+s)^4)^2 = 1 / Real.log (2+s)^8 := by
      rw [div_pow, one_pow, ← pow_mul]
    rwa [e, mul_one_div, div_le_iff₀ (by positivity)] at h9
  exact absurd (h8.trans_lt (k10 _ hJ0 hJ)) (lt_irrefl _)

theorem modulus_of (hs : UniformSaving.{v}) (hl : UniformLog.{v}) : UniformModulus.{v} := by
  obtain ⟨B,γ,r₀,hB,hγ,hr₀,h⟩ := uniform_bend hs hl
  have : 0 < r₀^γ := Real.rpow_pos_of_pos hr₀ _
  exact ⟨B,γ,2 + 2/r₀^γ,hB,hγ,by positivity,fun S _ X =>
    holder_of_bend (Speed.speed_convex X) (Speed.speedLipschitz.{v} S X) hγ hr₀ (h S X)⟩

/-- **`UniformSpeedUpper`**, from the saving of F4 and the spatial bound of F2. -/
theorem speedUpper_of (hs : UniformSaving.{v}) (hl : UniformLog.{v}) : UniformSpeedUpper.{v} := by
  obtain ⟨B,γ,r₀,hB,hγ,hr₀,h⟩ := uniform_bend hs hl
  refine ⟨γ,1,min r₀ 1,hγ,one_pos,lt_min hr₀ one_pos,min_le_right _ _,fun S _ X u h0 hu => ?_⟩
  rcases h0.eq_or_lt with rfl | hpos
  · rw [sub_self, Real.zero_rpow (by linarith), mul_zero]
  have k := h S X 0 (by rw [abs_zero]; exact hB.le) u hpos (hu.trans (min_le_left _ _))
  have hg := (Speed.speed_convex X)
  have he : X.speed (-u) = X.speed u := Speed.speed_even X u
  have h1 : X.speed 0 ≤ X.speed u := by
    have := hg.2 (mem_univ u) (mem_univ (-u)) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul, he] at this
    rw [show 1/2*u + 1/2*(-u) = 0 by ring] at this
    linarith
  simp only [bend, zero_add, zero_sub, he] at k
  rw [one_mul, add_comm, Real.rpow_add_one hpos.ne']
  linarith

end TetrominoDeposition.Mix
