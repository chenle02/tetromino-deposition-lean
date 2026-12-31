/-
Le Chen. The moments of the first bond from the local cover. Book, Chapter 15
(L:power-spatial-tail at distance one).
-/
module

public import TetrominoDeposition.Cell.BondNumbers
public import TetrominoDeposition.Cell.LocalTests
public import TetrominoDeposition.Cell.PriceMomentsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical

universe v

open SpatialTest IncrementSupply FlatIncrements Competition

/-- The pointwise bound behind the moment: a power of |x| against the levels
it exceeds. -/
lemma pow_le_levels {x : ℝ} (p : ℕ) {I : ℕ → ℝ≥0∞}
    (h : ∀ k : ℕ, 1 + (k:ℝ) < |x| → I k = 1) :
    ENNReal.ofReal (|x|^(p:ℝ)) ≤ 1 + ∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^p) * I k := by
  rw [Real.rpow_natCast]
  by_cases h1 : |x| ≤ 1
  · refine le_trans ?_ le_self_add
    rw [ENNReal.ofReal_le_one]
    exact pow_le_one₀ (abs_nonneg _) h1
  · rw [not_le] at h1
    have hc2 : 2 ≤ ⌈|x|⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
    obtain ⟨k,hk⟩ : ∃ k : ℕ, k + 2 = ⌈|x|⌉₊ := ⟨⌈|x|⌉₊ - 2,Nat.sub_add_cancel hc2⟩
    have hkr : (k:ℝ) + 2 = (⌈|x|⌉₊ : ℝ) := by exact_mod_cast hk
    have up : |x| ≤ (k:ℝ) + 2 := by rw [hkr]; exact Nat.le_ceil _
    have lo : 1 + (k:ℝ) < |x| := by
      have := Nat.ceil_lt_add_one (abs_nonneg x)
      rw [← hkr] at this; linarith
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (le_tsum (fun k : ℕ => ENNReal.ofReal (((k:ℝ)+2)^p) * I k) k)
    rw [h k lo, mul_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) up p)

theorem bondFromCover : BondFromCover.{v} := by
  intro α hα hcov
  obtain ⟨D,_,H⟩ := hcov
  obtain ⟨A,C,c,hA,hC,hc,Hc⟩ := H (1/2) (by norm_num) (by norm_num)
  choose Mp r₁ r₂ hM h10 h11 h20 h21 hterm using fun p : ℕ => tail_term hA hC hc D p
  obtain ⟨Kp,hKd⟩ : ∃ Kp : ℕ → ℝ≥0∞, Kp = fun p => 1 + ENNReal.ofReal (Mp p) *
      (1 - ENNReal.ofReal (r₁ p))⁻¹ * (1 - ENNReal.ofReal (r₂ p))⁻¹ := ⟨_,rfl⟩
  have hK : ∀ p, Kp p ≠ ∞ := by
    intro p
    rw [hKd]
    have i₁ : (1 - ENNReal.ofReal (r₁ p))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by
      rw [ne_eq, tsub_eq_zero_iff_le, not_le]; exact ENNReal.ofReal_lt_one.2 (h11 p))
    have i₂ : (1 - ENNReal.ofReal (r₂ p))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by
      rw [ne_eq, tsub_eq_zero_iff_le, not_le]; exact ENNReal.ofReal_lt_one.2 (h21 p))
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top i₁) i₂⟩
  refine ⟨fun p => (Kp p).toReal,fun Ω _ P _ N M h t _ p => ?_⟩
  obtain ⟨X,hXd⟩ : ∃ X : Ω → ℝ, X = diff N M t 1 := ⟨_,rfl⟩
  have hX : X = diffScore N M t 1 0 := by
    rw [hXd]; funext ω; simp only [diff, field, diffScore, Nat.cast_one]
  have hpm := priceMoments.2 α Ω P N M h t 1 le_rfl
  have hint : ∀ k : ℕ, Integrable (fun ω => X ω ^ k) P := by rw [hX]; exact hpm.2.1
  have hmeas : AEMeasurable X P := by
    have := (hint 1).aemeasurable
    simpa only [pow_one] using this
  have hintp : Integrable (fun ω => |X ω|^(p:ℝ)) P := by
    refine (hint p).abs.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Real.rpow_natCast, abs_pow]
  rw [← hXd]
  refine ⟨hmeas,hintp,?_⟩
  rw [Real.one_rpow, mul_one]
  -- the tests at each integer allowance
  have Hk : ∀ k : ℕ, ∃ F : ℕ → Set ClockField,
      (∀ᵐ ω ∂P, 1 + (k:ℝ) < |X ω| → ∃ j, fieldOf (N ω) (M ω) ∈ F j) ∧
      (∀ j, P.real {ω | fieldOf (N ω) (M ω) ∈ F j} ≤
        C * (1 + scaleAt (((1:ℕ):ℝ)+k) A j)^C *
          Real.exp (-(c * (1:ℝ)^D * scaleAt (((1:ℕ):ℝ)+k) A j * A^(-((j:ℝ)*(1/2)))))) ∧
      ∀ j, MeasurableSet (F j) := by
    intro k
    obtain ⟨F,hloc,hF⟩ := Hc t 0 1 le_rfl 1 (k:ℝ) one_pos le_rfl (Nat.cast_nonneg k)
    obtain ⟨h₁,h₂⟩ := hF Ω P N M h
    refine ⟨F,?_,h₂,fun j => (hloc j).measurableSet⟩
    filter_upwards [h₁] with ω hω hlt
    refine hω ?_
    have e : |rest (N ω) (marks (M ω)) t (0+((1:ℕ):ℤ)) - rest (N ω) (marks (M ω)) t 0| = |X ω| := by
      rw [hXd, abs_sub_comm]; rfl
    rw [e]
    simpa only [one_mul, Nat.cast_one] using hlt
  choose F hae hpr hms using Hk
  obtain ⟨U,hUd⟩ : ∃ U : ℕ → Set Ω, U = fun k => ⋃ j, {ω | fieldOf (N ω) (M ω) ∈ F k j} := ⟨_,rfl⟩
  have hFm : ∀ k j, MeasurableSet {ω | fieldOf (N ω) (M ω) ∈ F k j} := fun k j =>
    (clocks_meas h) (hms k j)
  have hUm : ∀ k, MeasurableSet (U k) := fun k => by
    rw [hUd]; exact MeasurableSet.iUnion fun j => hFm k j
  have hPU : ∀ k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^p) * P (U k) ≤
      ∑' j : ℕ, ENNReal.ofReal (Mp p * r₁ p ^ k * r₂ p ^ j) := by
    intro k
    have hw : (0:ℝ) ≤ ((k:ℝ)+2)^p := by positivity
    calc ENNReal.ofReal (((k:ℝ)+2)^p) * P (U k)
        ≤ ENNReal.ofReal (((k:ℝ)+2)^p) * ∑' j, P {ω | fieldOf (N ω) (M ω) ∈ F k j} := by
          gcongr; rw [hUd]; exact measure_iUnion_le _
      _ = ∑' j, ENNReal.ofReal (((k:ℝ)+2)^p) * P {ω | fieldOf (N ω) (M ω) ∈ F k j} :=
          ENNReal.tsum_mul_left.symm
      _ ≤ _ := by
          refine tsum_le_tsum fun j => ?_
          rw [← ofReal_measureReal, ← ENNReal.ofReal_mul hw]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hpr k j) hw).trans
            (hterm p k j))
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (|X ω|^(p:ℝ)) ≤
      1 + ∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^p) * (U k).indicator 1 ω := by
    filter_upwards [ae_all_iff.2 hae] with ω hω
    refine pow_le_levels p fun k hk => ?_
    obtain ⟨j,hj⟩ := hω k hk
    have hin : ω ∈ U k := by rw [hUd]; exact mem_iUnion.2 ⟨j,hj⟩
    rw [indicator_of_mem hin]; rfl
  have hl : ∫⁻ ω, ENNReal.ofReal (|X ω|^(p:ℝ)) ∂P ≤ Kp p := by
    have r0 := (h10 p).le
    have r0' := (h20 p).le
    calc ∫⁻ ω, ENNReal.ofReal (|X ω|^(p:ℝ)) ∂P
        ≤ ∫⁻ ω, (1 + ∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^p) * (U k).indicator 1 ω) ∂P :=
          lintegral_mono_ae hpt
      _ = 1 + ∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^p) * P (U k) := by
          have e₁ : ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^p) * (U k).indicator 1 ω ∂P =
              ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (((k:ℝ)+2)^p) * (U k).indicator 1 ω ∂P :=
            lintegral_tsum fun k => ((measurable_one.indicator (hUm k)).const_mul _).aemeasurable
          rw [lintegral_add_left measurable_const, lintegral_one, measure_univ, e₁]
          refine congrArg _ (tsum_congr fun k => ?_)
          rw [lintegral_const_mul _ (measurable_one.indicator (hUm k)),
            lintegral_indicator_one (hUm k)]
      _ ≤ 1 + ∑' k : ℕ, ∑' j : ℕ, ENNReal.ofReal (Mp p * r₁ p ^ k * r₂ p ^ j) := by
          gcongr with k; exact hPU k
      _ = Kp p := by
          rw [hKd]
          congr 1
          have e : ∀ k j : ℕ, ENNReal.ofReal (Mp p * r₁ p ^ k * r₂ p ^ j) =
              ENNReal.ofReal (Mp p) * ENNReal.ofReal (r₁ p) ^ k * ENNReal.ofReal (r₂ p) ^ j := by
            intro k j
            rw [ENNReal.ofReal_mul (mul_nonneg (hM p) (pow_nonneg r0 k)),
              ENNReal.ofReal_mul (hM p), ENNReal.ofReal_pow r0, ENNReal.ofReal_pow r0']
          simp only [e, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => by positivity)
    hintp.aestronglyMeasurable]
  exact ENNReal.toReal_mono (hK p) hl

end TetrominoDeposition.Cell
