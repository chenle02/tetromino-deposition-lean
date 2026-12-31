/-
Le Chen. The gain with endpoint prices (row 4, unit 4G): the deterministic and
measure-theoretic steps of the proof of L:rc-gain, stated abstractly. The difference of two
means as the integral of the difference of the distribution functions; equal tails give equal
laws; the choice of the level (Chapter 17).
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Ring

namespace ArcGain

section Layer

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma layer_integrableOn [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    (hnn : 0 ≤ᵐ[P] X) : IntegrableOn (fun t => P.real {ω | t < X ω}) (Ioi 0) := by
  have hanti : Antitone (fun t => P.real {ω | t < X ω}) :=
    fun a b hab => measureReal_mono (fun ω (h : b < X ω) => lt_of_le_of_lt hab h)
  refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
  have key := lintegral_eq_lintegral_meas_lt P hnn hX.aemeasurable
  unfold HasFiniteIntegral
  calc ∫⁻ t in Ioi 0, ‖P.real {ω | t < X ω}‖ₑ ≤ ∫⁻ t in Ioi 0, P {ω | t < X ω} := by
        refine lintegral_mono fun t => ?_
        rw [Real.eNorm_of_nonneg measureReal_nonneg, measureReal_def]
        exact ENNReal.ofReal_toReal_le
    _ < ∞ := by rw [← key]; exact hX.lintegral_lt_top

/-- The difference of two means is at least κ ℓ when the distribution
function of X dominates that of Y everywhere, by at least κ on [a, a + ℓ]. -/
theorem gap_of_levels [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Integrable X P)
    (hY : Integrable Y P) (c₀ : ℝ) (hXl : ∀ ω, -c₀ ≤ X ω) (hYl : ∀ ω, -c₀ ≤ Y ω)
    (hpos : ∀ s, P.real {ω | Y ω ≤ s} ≤ P.real {ω | X ω ≤ s})
    (a ℓ κ : ℝ) (hℓ : 0 ≤ ℓ)
    (hgap : ∀ s ∈ Icc a (a + ℓ), κ ≤ P.real {ω | X ω ≤ s} - P.real {ω | Y ω ≤ s}) :
    κ * ℓ ≤ (∫ ω, Y ω ∂P) - ∫ ω, X ω ∂P := by
  set c : ℝ := |c₀| + |a| + 1 with hc
  have hX' : Integrable (fun ω => X ω + c) P := hX.add (integrable_const c)
  have hY' : Integrable (fun ω => Y ω + c) P := hY.add (integrable_const c)
  have hXn : 0 ≤ᵐ[P] fun ω => X ω + c := Filter.Eventually.of_forall fun ω => by
    have := hXl ω; have := le_abs_self c₀; have := abs_nonneg a
    show 0 ≤ X ω + c; linarith
  have hYn : 0 ≤ᵐ[P] fun ω => Y ω + c := Filter.Eventually.of_forall fun ω => by
    have := hYl ω; have := le_abs_self c₀; have := abs_nonneg a
    show 0 ≤ Y ω + c; linarith
  have eX : ∫ ω, X ω + c ∂P = (∫ ω, X ω ∂P) + c := by
    rw [integral_add hX (integrable_const c)]; simp
  have eY : ∫ ω, Y ω + c ∂P = (∫ ω, Y ω ∂P) + c := by
    rw [integral_add hY (integrable_const c)]; simp
  have lX := hX'.integral_eq_integral_meas_lt hXn
  have lY := hY'.integral_eq_integral_meas_lt hYn
  have iX := layer_integrableOn hX' hXn
  have iY := layer_integrableOn hY' hYn
  let h := fun t : ℝ => P.real {ω | t < Y ω + c} - P.real {ω | t < X ω + c}
  have hh : ∀ t, h t = P.real {ω | X ω ≤ t - c} - P.real {ω | Y ω ≤ t - c} := by
    intro t
    have e₁ : {ω | t < Y ω + c} = {ω | Y ω ≤ t - c}ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]; constructor <;> intro <;> linarith
    have e₂ : {ω | t < X ω + c} = {ω | X ω ≤ t - c}ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]; constructor <;> intro <;> linarith
    have nY : NullMeasurableSet {ω | Y ω ≤ t - c} P :=
      hY.aemeasurable.nullMeasurable measurableSet_Iic
    have nX : NullMeasurableSet {ω | X ω ≤ t - c} P :=
      hX.aemeasurable.nullMeasurable measurableSet_Iic
    simp only [h, e₁, e₂, probReal_compl_eq_one_sub₀ nY, probReal_compl_eq_one_sub₀ nX]
    ring
  have hdiff : (∫ ω, Y ω ∂P) - ∫ ω, X ω ∂P = ∫ t in Ioi 0, h t := by
    rw [integral_sub iY iX, ← lY, ← lX, eX, eY]; ring
  rw [hdiff]
  have hnn : ∀ t, 0 ≤ h t := fun t => by rw [hh]; linarith [hpos (t - c)]
  have hsub : Icc (a + c) (a + c + ℓ) ⊆ Ioi 0 := by
    intro t ht
    have := neg_abs_le a; have := abs_nonneg c₀
    show 0 < t; linarith [ht.1]
  have hint : IntegrableOn h (Ioi 0) := iY.sub iX
  calc κ * ℓ = κ * volume.real (Icc (a + c) (a + c + ℓ)) := by
        rw [Real.volume_real_Icc_of_le (by linarith)]; ring
    _ ≤ ∫ t in Icc (a + c) (a + c + ℓ), h t := by
        refine setIntegral_ge_of_const_le_real measurableSet_Icc (by simp) ?_
          (hint.mono_set hsub)
        intro t ht
        rw [hh]
        exact hgap (t - c) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    _ ≤ ∫ t in Ioi 0, h t :=
        setIntegral_mono_set hint (Filter.Eventually.of_forall hnn)
          (Filter.Eventually.of_forall hsub)

/-- Real random variables with equal tails at every level have equal laws. -/
theorem identDistrib_of_tails {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y Q)
    (h : ∀ s : ℝ, P.real {ω | s < X ω} = Q.real {ω | s < Y ω}) : IdentDistrib X Y P Q := by
  refine ⟨hX, hY, ?_⟩
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun s => ?_
  have e : Iic s = (Ioi s)ᶜ := (compl_Ioi).symm
  rw [e, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    Measure.map_apply_of_aemeasurable hX measurableSet_Ioi,
    Measure.map_apply_of_aemeasurable hY measurableSet_Ioi]
  congr 1
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h s)

end Layer

section Levels

/-- The choice of the level: along the levels −Δ + iσ, i ≤ J, the
distribution function drops below its 3/4 power at some step. -/
theorem level_select (Φ : ℝ → ℝ) (hmono : Monotone Φ) (pG Δ σ : ℝ) (J : ℕ) (hp : 0 < pG)
    (h0 : pG / 2 ≤ Φ (-Δ)) (hhalf : Φ (-(Δ / 2)) ≤ 1 / 4) (hJ : (J : ℝ) * σ ≤ Δ / 2)
    (hlog : (3 / 4 : ℝ) ^ J * (-Real.log (pG / 2)) < Real.log 4) :
    ∃ i : ℕ, i < J ∧ Φ (-Δ + (i + 1) * σ) ≤ Φ (-Δ + i * σ) ^ (3 / 4 : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hpos0 : 0 < Φ (-Δ) := lt_of_lt_of_le (by positivity) h0
  have key : ∀ k : ℕ, k ≤ J → 0 < Φ (-Δ + k * σ) ∧
      -Real.log (Φ (-Δ + k * σ)) ≤ (3 / 4 : ℝ) ^ k * (-Real.log (Φ (-Δ))) := by
    intro k
    induction k with
    | zero => intro _; simpa using hpos0
    | succ k ih =>
      intro hk
      obtain ⟨hpk, hlk⟩ := ih (by omega)
      have hlt := hcon k (by omega)
      have hrp : 0 < Φ (-Δ + k * σ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hpk _
      have hpk' : 0 < Φ (-Δ + ((k + 1 : ℕ) : ℝ) * σ) := by
        push_cast; exact lt_trans hrp hlt
      refine ⟨hpk', ?_⟩
      have hlog' : Real.log (Φ (-Δ + k * σ) ^ (3 / 4 : ℝ)) <
          Real.log (Φ (-Δ + ((k + 1 : ℕ) : ℝ) * σ)) := by
        push_cast; exact Real.log_lt_log hrp hlt
      rw [Real.log_rpow hpk] at hlog'
      rw [pow_succ]
      nlinarith
  obtain ⟨hpJ, hlJ⟩ := key J le_rfl
  have hl0 : -Real.log (Φ (-Δ)) ≤ -Real.log (pG / 2) :=
    neg_le_neg (Real.log_le_log (by positivity) h0)
  have hJpos : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ J := by positivity
  have hlt4 : -Real.log (Φ (-Δ + J * σ)) < Real.log 4 := by nlinarith
  have hgt : 1 / 4 < Φ (-Δ + J * σ) := by
    have : Real.log (1 / 4) < Real.log (Φ (-Δ + J * σ)) := by
      rw [one_div, Real.log_inv]; linarith
    exact (Real.log_lt_log_iff (by norm_num) hpJ).mp this
  have hle : Φ (-Δ + J * σ) ≤ 1 / 4 := (hmono (by linarith)).trans hhalf
  linarith

/-- At the selected level the right side of E:rc-two stays above pG/4 on
an interval of length A. -/
theorem level_gap (Φ : ℝ → ℝ) (hmono : Monotone Φ) (hnn : ∀ s, 0 ≤ Φ s) (pG A Pr s₀ σ : ℝ)
    (hp : 0 < pG) (hx0 : pG / 2 ≤ Φ s₀) (hx1 : Φ s₀ ≤ 1 / 4)
    (hdrop : Φ (s₀ + σ) ≤ Φ s₀ ^ (3 / 4 : ℝ)) (hσ : A + 2 * Pr ≤ σ) :
    ∀ s ∈ Icc s₀ (s₀ + A), pG / 4 ≤ Φ s - Φ (s + 2 * Pr) ^ 2 := by
  intro s hs
  set x := Φ s₀ with hx
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx0
  have h1 : x ≤ Φ s := hmono hs.1
  have h2 : Φ (s + 2 * Pr) ≤ x ^ (3 / 4 : ℝ) :=
    (hmono (by linarith [hs.2])).trans hdrop
  have h3 : Φ (s + 2 * Pr) ^ 2 ≤ (x ^ (3 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (hnn _) h2 2
  have h4 : (x ^ (3 / 4 : ℝ)) ^ 2 = x * Real.sqrt x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, Real.sqrt_eq_rpow]
    rw [show (3 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hxpos, Real.rpow_one]
  have h5 : Real.sqrt x ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx1
  have h6 : x * Real.sqrt x ≤ x / 2 := by nlinarith
  linarith

end Levels

end ArcGain

end TetrominoDeposition.Ring
