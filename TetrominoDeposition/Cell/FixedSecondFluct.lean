/-
Le Chen. FixedTests step 2, the fluctuations: L(s) ≤ C √m + C K e^{−cz} with m ≥ 1 and z K B
≤ (m − 1)/2. Book, Chapter 15. With K = M₀ D, h = 1/B and m = ⌈A D B⌉ this is L(s) ≤ C √(A D
B) + C e^{−cA} D.

Inputs, as hypotheses of `fluct`:
* `FixedMeetLower α` (E:fixed-meet-lower at every age);
* the first tails at allowance K and slope h, in the form of
  `FirstFlatTails`' conclusion at age s: flatRisk ≤ C e^{−cz} for z ≥ 1, at
  every terminal site y;
* E:fixed-oscillation for the flat field at age s and radius m, as an
  `Endgame.Moment` at q = 1 (the form `spatialOscillation` supplies).

Proved here, with no holes:
* `interval_mass`: ∫_ℝ √(p(1−p)) ≤ 4 (5 + √(1536 C)/c²) K from the two-sided
  tail at thresholds z K, and the integrand is integrable (domination by a
  Cauchy density);
* `fluct`: the bound above; the integrability guards of `FixedMeetLower`
  are discharged, not assumed.
-/
module

public import TetrominoDeposition.Cell.FixedSecondAnnuli
public import TetrominoDeposition.Cell.FixedTailsRisk
public import Mathlib.Probability.Distributions.Cauchy

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Cell.FixedSecond

open Graphical Endgame FixedTails ProbabilityTheory

universe u

/-- A quartic bound for the exponential tail. -/
lemma exp_quartic {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 24 / x^4 := by
  have h := Real.pow_div_factorial_le_exp (x := x) hx.le 4
  have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h24, div_le_iff₀ (by norm_num)] at h
  have he := Real.exp_pos x
  rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ he]
  linarith

/-- Pointwise domination of √(p(1−p)) by a Cauchy profile in w. -/
lemma sqrt_pq_le {p C c w : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (htail : 2 < |w| → p * (1 - p) ≤ C * Real.exp (-(c * (|w|/2)))) :
    Real.sqrt (p * (1 - p)) ≤ (5 + Real.sqrt (1536 * C) / c^2) * (1 + w^2)⁻¹ := by
  set b := Real.sqrt (1536 * C) / c^2 with hb_def
  set a := 5 + b with ha_def
  have hb : 0 ≤ b := by positivity
  have hw1 : 0 < 1 + w^2 := by positivity
  have hr : 0 ≤ a * (1 + w^2)⁻¹ := by positivity
  rw [Real.sqrt_le_left hr]
  have hsq : w^2 = |w|^2 := (sq_abs w).symm
  rcases le_or_gt |w| 2 with hw | hw
  · have h14 : p * (1 - p) ≤ 1/4 := by nlinarith [sq_nonneg (p - 1/2)]
    have h1 : 1 ≤ a * (1 + w^2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hw1]
      have : |w|^2 ≤ 4 := by nlinarith [abs_nonneg w]
      nlinarith
    nlinarith
  · have hW : 0 < |w| := by linarith
    have hx : 0 < c * (|w|/2) := by positivity
    have h1 := htail hw
    have h2 : C * Real.exp (-(c * (|w|/2))) ≤ C * (24 / (c * (|w|/2))^4) :=
      mul_le_mul_of_nonneg_left (exp_quartic hx) hC
    have hb2 : b^2 = 1536 * C / c^4 := by
      rw [hb_def, div_pow, Real.sq_sqrt (by positivity)]; ring
    have hab : b^2 ≤ a^2 := pow_le_pow_left₀ hb (by linarith) 2
    have hW4 : (1 + |w|^2)^2 ≤ 4 * |w|^4 := by
      have h1 : 1 + |w|^2 ≤ 2 * |w|^2 := by nlinarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have e : (2 * |w|^2)^2 = 4 * |w|^4 := by ring
      linarith
    have e1 : C * (24 / (c * (|w|/2))^4) = b^2 / (4 * |w|^4) := by
      rw [hb2]; field_simp; ring
    have e2 : (a * (1 + w^2)⁻¹)^2 = a^2 / (1 + |w|^2)^2 := by
      rw [hsq]; field_simp
    rw [e2]
    calc p * (1 - p) ≤ b^2 / (4 * |w|^4) := h1.trans (h2.trans_eq e1)
      _ ≤ b^2 / (1 + |w|^2)^2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hW4
      _ ≤ a^2 / (1 + |w|^2)^2 := div_le_div_of_nonneg_right hab (by positivity)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- the integral in E:fixed-meet-lower is at most a constant times K, from the two-sided tail of Y
about μ at thresholds z K. -/
lemma interval_mass {Y : Ω → ℝ} {μ K C c : ℝ} (hK : 0 < K) (hC : 0 ≤ C) (hc : 0 < c)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z*K < |Y ω - μ|} ≤ C * Real.exp (-(c*z))) :
    Integrable (fun z : ℝ => Real.sqrt (P.real {ω | z < Y ω} * (1 - P.real {ω | z < Y ω}))) ∧
    ∫ z, Real.sqrt (P.real {ω | z < Y ω} * (1 - P.real {ω | z < Y ω})) ≤
      4 * (5 + Real.sqrt (1536 * C) / c^2) * K := by
  set a := 5 + Real.sqrt (1536 * C) / c^2 with ha_def
  have ha : 0 ≤ a := by positivity
  let p : ℝ → ℝ := fun z => P.real {ω | z < Y ω}
  let g : ℝ → ℝ := fun z => Real.sqrt (p z * (1 - p z))
  have hp0 : ∀ z, 0 ≤ p z := fun z => measureReal_nonneg
  have hp1 : ∀ z, p z ≤ 1 := fun z => measureReal_le_one
  have hanti : Antitone p := fun z z' hzz' =>
    measureReal_mono (fun ω (hω : z' < Y ω) => (show z < Y ω from lt_of_le_of_lt hzz' hω))
  have hpm : Measurable p := hanti.measurable
  have hgm : Measurable g :=
    Real.continuous_sqrt.measurable.comp (hpm.mul (measurable_const.sub hpm))
  set γ : ℝ≥0 := ⟨K, hK.le⟩ with hγ
  have hγK : (γ : ℝ) = K := rfl
  have hdom : ∀ z, g z ≤ (a * Real.pi * K) * cauchyPDFReal μ γ z := by
    intro z
    have hpt : g z ≤ a * (1 + ((z - μ)/K)^2)⁻¹ := by
      refine sqrt_pq_le hC hc fun hw => ?_
      set w := (z - μ)/K with hw_def
      have hwK : w * K = z - μ := by rw [hw_def]; field_simp
      rcases lt_or_gt_of_ne (show w ≠ 0 by intro h0; rw [h0, abs_zero] at hw; linarith)
        with hneg | hpos
      · -- left tail: 1 − p(z) ≤ P{Y ≤ z}
        have habs : |w| = -w := abs_of_neg hneg
        have hz1 : 1 ≤ |w|/2 := by linarith
        have hsub : {ω | Y ω ≤ z} ⊆ {ω | |w|/2*K < |Y ω - μ|} := by
          intro ω (hω : Y ω ≤ z)
          show |w|/2*K < |Y ω - μ|
          have : |w|/2*K < -(Y ω - μ) := by rw [habs]; nlinarith
          exact this.trans_le (neg_le_abs _)
        have hcov : (1:ℝ) ≤ p z + P.real {ω | Y ω ≤ z} := by
          have hu : (univ : Set Ω) = {ω | z < Y ω} ∪ {ω | Y ω ≤ z} := by
            ext ω; simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]; exact lt_or_ge z (Y ω)
          have := measureReal_union_le (μ := P) {ω | z < Y ω} {ω | Y ω ≤ z}
          rw [← hu, probReal_univ] at this
          exact this
        have hq : 1 - p z ≤ C * Real.exp (-(c * (|w|/2))) :=
          by linarith [(measureReal_mono hsub).trans (ht _ hz1)]
        calc p z * (1 - p z) ≤ 1 * (1 - p z) :=
              mul_le_mul_of_nonneg_right (hp1 z) (by linarith [hp1 z])
          _ ≤ C * Real.exp (-(c * (|w|/2))) := by linarith
      · -- right tail: p(z) ≤ P{(w/2) K < |Y − μ|}
        have habs : |w| = w := abs_of_pos hpos
        have hz1 : 1 ≤ |w|/2 := by linarith
        have hsub : {ω | z < Y ω} ⊆ {ω | |w|/2*K < |Y ω - μ|} := by
          intro ω (hω : z < Y ω)
          show |w|/2*K < |Y ω - μ|
          have : |w|/2*K < Y ω - μ := by rw [habs]; nlinarith
          exact this.trans_le (le_abs_self _)
        have hq : p z ≤ C * Real.exp (-(c * (|w|/2))) :=
          (measureReal_mono hsub).trans (ht _ hz1)
        calc p z * (1 - p z) ≤ p z * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [hp0 z]) (hp0 z)
          _ ≤ C * Real.exp (-(c * (|w|/2))) := by linarith
    refine hpt.trans_eq ?_
    rw [cauchyPDFReal_def']
    push_cast [hγK]
    field_simp
  have iD : Integrable (fun z => (a * Real.pi * K) * cauchyPDFReal μ γ z) :=
    (integrable_cauchyPDFReal μ).const_mul _
  have iG : Integrable g := by
    refine Integrable.mono' iD hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hdom z
  refine ⟨iG, ?_⟩
  have hγ0 : γ ≠ 0 := by
    intro h0; have := congrArg (fun x : ℝ≥0 => (x:ℝ)) h0; simp [hγK] at this; linarith
  calc ∫ z, g z ≤ ∫ z, (a * Real.pi * K) * cauchyPDFReal μ γ z :=
        integral_mono iG iD hdom
    _ = a * Real.pi * K := by rw [integral_const_mul, integral_cauchyPDFReal_eq_one μ hγ0, mul_one]
    _ ≤ 4 * a * K := by
        have := Real.pi_le_four
        have hk := hK.le
        nlinarith [mul_nonneg ha hk]

/-- A larger start radius is harder to miss. -/
lemma missed_mono {y : ℤ} {r r' : ℝ} {n : Counts} {b : Bits} {s : Time} {X : Profile ℝ}
    (hr : r' ≤ r) (h : missed .start y r n b s X) : missed .start y r' n b s X := by
  obtain ⟨p, hp, he, hw⟩ := h
  refine ⟨p, hp, he, fun hw' => hw ?_⟩
  change distance p.2.1 y ≤ r' at hw'
  change distance p.2.1 y ≤ r
  linarith

variable {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- With the meeting bound, the first tails at allowance K and slope h, and the oscillation of the
flat field at radius m: if z K/h ≤ (m − 1)/2 then L(s) ≤ C_o √m + 8 a K √(2 C e^{−cz}). -/
theorem fluct (hm : MarkedClocks α P N M) (hmeet : FixedMeetLower.{u} α) (s : Time)
    {v K h C c Co z : ℝ} {m : ℕ} (hK : 0 < K) (hC : 0 ≤ C) (hc : 0 < c)
    (hm1 : 1 ≤ m) (hz : 1 ≤ z) (hzm : z*K/h ≤ ((m:ℝ) - 1)/2)
    (hrisk : ∀ (y : ℤ) (z : ℝ), 1 ≤ z →
      flatRisk P N M v s y (z*K) (z*K/h) ≤ C * Real.exp (-(c*z)))
    (hosc : Endgame.Moment P (fun ω => Gaussian.oscillation m 0
      (fun i => scoreFromZero N (marks ∘ M) .output 0 i s ω)) 1 Co (Real.sqrt m)) :
    ∫ ω, |height (N ω) (M ω) s 0 0 - ∫ ω', height (N ω') (M ω') s 0 0 ∂P| ∂P ≤
      Co * Real.sqrt m +
        2 * (4 * (5 + Real.sqrt (1536 * C) / c^2) * K) * Real.sqrt (2 * (C * Real.exp (-(c*z)))) := by
  set a := 5 + Real.sqrt (1536 * C) / c^2 with ha_def
  have ha : 0 ≤ a := by positivity
  let H : ℤ → Ω → ℝ := fun y ω => height (N ω) (M ω) s y 0
  let S : ℤ → Ω → ℝ := fun y ω => scoreFromZero N (marks ∘ M) .output 0 y s ω
  have hHS : ∀ y, ∀ᵐ ω ∂P, S y ω = H y ω := fun y => by
    filter_upwards [search_event hm.1] with ω hω
    exact flat_window hω.1 (marks (M ω)) (initialWindow s) y
  have iH : ∀ y, Integrable (H y) P := fun y =>
    (Competition.score_int hm s y 0).congr (hHS y)
  -- the two parts of flatRisk
  have hpt : ∀ z : ℝ, 1 ≤ z →
      P.real {ω | z*K < |H 0 ω - (s:ℝ)*v|} ≤ C * Real.exp (-(c*z)) := fun z hz => by
    have := hrisk 0 z hz
    unfold flatRisk at this
    linarith [measureReal_nonneg (μ := P)
      (s := {ω | missed .start 0 (z*K/h) (N ω) (M ω) s 0})]
  have hmiss : ∀ y : ℤ,
      P.real {ω | missed .start y (((m:ℝ) - 1)/2) (N ω) (M ω) s 0} ≤
        C * Real.exp (-(c*z)) := fun y => by
    have := hrisk y z hz
    unfold flatRisk at this
    have h1 := measureReal_nonneg (μ := P)
      (s := {ω | z*K < |height (N ω) (M ω) s y 0 - (s:ℝ)*v|})
    have h2 : P.real {ω | missed .start y (((m:ℝ) - 1)/2) (N ω) (M ω) s 0} ≤
        P.real {ω | missed .start y (z*K/h) (N ω) (M ω) s 0} :=
      measureReal_mono fun ω hω => missed_mono hzm hω
    linarith
  -- the integral term
  obtain ⟨iG, hI⟩ := interval_mass (P := P) (Y := H 0) (μ := (s:ℝ)*v) hK hC hc hpt
  have hI0 : 0 ≤ ∫ z, Real.sqrt (P.real {ω | z < H 0 ω} * (1 - P.real {ω | z < H 0 ω})) :=
    integral_nonneg fun _ => Real.sqrt_nonneg _
  -- the meeting bound
  have hml := hmeet Ω P N M hm s m hm1
  dsimp only at hml
  have hmeet' := hml (iH 0) (iH m) iG
  -- the oscillation term
  have hdiff : ∫ ω, |H m ω - H 0 ω| ∂P ≤ Co * Real.sqrt m := by
    obtain ⟨_, hoi, hol⟩ := hosc
    simp only [Real.rpow_one] at hoi hol
    have hmem : (m:ℤ) ∈ Gaussian.radius m := by
      simp only [Gaussian.radius, Finset.mem_Icc]; omega
    have hle : ∀ᵐ ω ∂P, |H m ω - H 0 ω| ≤
        |Gaussian.oscillation m 0 (fun i => S i ω)| := by
      filter_upwards [hHS m, hHS 0] with ω h1 h2
      rw [← h1, ← h2]
      refine le_trans ?_ (le_abs_self _)
      unfold Gaussian.oscillation
      simpa only [zero_add] using Finset.le_sup' (fun i => |S (0 + i) ω - S 0 ω|) hmem
    exact (integral_mono_ae ((iH m).sub (iH 0)).abs hoi hle).trans hol
  have hsq : Real.sqrt (P.real {ω | missed .start 0 (((m:ℝ) - 1)/2) (N ω) (M ω) s 0} +
      P.real {ω | missed .start ((m:ℕ):ℤ) (((m:ℝ) - 1)/2) (N ω) (M ω) s 0}) ≤
      Real.sqrt (2 * (C * Real.exp (-(c*z)))) :=
    Real.sqrt_le_sqrt (by linarith [hmiss 0, hmiss m])
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ) ≤ 2)) hsq
    (Real.sqrt_nonneg _) (by positivity)
  change (∫ ω, |H 0 ω - ∫ ω', H 0 ω' ∂P| ∂P) - (∫ ω, |H m ω - H 0 ω| ∂P) ≤ _ at hmeet'
  change ∫ ω, |H 0 ω - ∫ ω', H 0 ω' ∂P| ∂P ≤ _
  linarith

end TetrominoDeposition.Cell.FixedSecond
