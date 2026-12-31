/-
Le Chen. The number of near winners for a cut close to the age of the
source. All paths of the source stay within a multiple of the radius R, outside events of
exponentially small chance, so the moments are at most powers of R. Book, Chapter 19,
L:mix-count, the short search.
-/
module

public import TetrominoDeposition.Mix.CountWeight
public import TetrominoDeposition.Mix.MeshTests
public import TetrominoDeposition.Mix.TouchWins

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T r : Time}

/-- The displacement test of one site as an event of the clock field. -/
lemma calm_one {R : ℝ} (hR : 1 ≤ R) (hr : r ≤ T) (hT : (T:ℝ) - r ≤ 2 * R) (y : ℤ) :
    ∃ V : Set ClockField, MeasurableSet V ∧
      X.law {ω | clocksOf X.N X.B ω ∈ V} ≤ ENNReal.ofReal (3 * Real.exp (-(3 * R))) ∧
      ∀ᵐ ω ∂X.law, clocksOf X.N X.B ω ∉ V → RedrawTest R r T {y} (eClocks X ω) (sNoise X ω) := by
  obtain ⟨F,f1,f2,f3⟩ := redraw_event (Y := {y}) (Bridge.noise_law X).toStickyNoise hR hr hT
  have loc := box_local X (nearSites R {y}) hr
  refine ⟨boxTest X (nearSites R {y}) r T F,(boxTest_local X f1).measurableSet,?_,?_⟩
  · rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
    change X.law.real _ ≤ _
    refine (le_of_eq (measureReal_congr ?_)).trans (f3.trans (le_of_eq (by simp)))
    filter_upwards [loc] with ω g
    exact g F
  · filter_upwards [f2, loc] with ω g1 g2 g3
    by_contra hno
    exact g3 ((g2 F).2 (g1 hno))

/-- The number of near sites when no path of the source moves far. -/
lemma short_count {R : ℝ} (hR : 1 ≤ R) (hr : r ≤ T) (y : ℤ) (h : ℝ) {ω : S}
    (hg : good (eClocks X ω)) (read : SiteReads X (clocksOf X.N X.B ω))
    (t : RedrawTest R r T {y} (eClocks X ω) (sNoise X ω)) :
    winCount X T r y h (clocksOf X.N X.B ω) ≤ ENNReal.ofReal (61 * R) := by
  have sub : siteSet (clocksOf X.N X.B ω) (X.physical r) (X.physical T) y (h / X.d) ⊆
      ((sitesIn y (30 * R) : Finset ℤ) : Set ℤ) := by
    intro i hi
    obtain ⟨c,v,k,-⟩ := ((read T r hr y h i).1 hi).route hg
    exact Finset.mem_coe.2 (mem_sitesIn.2 (t.calmer (unit_pos X).le (mesh_le_one X)
      (Finset.mem_singleton_self y) ⟨hr,le_rfl⟩ ⟨le_rfl,hr⟩ k).1)
  have g := encard_le_encard sub
  rw [encard_coe_eq_coe_finsetCard] at g
  have g' := ENat.toENNReal_le.2 g
  rw [ENat.toENNReal_coe] at g'
  refine g'.trans ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((card_sitesIn y (by linarith)).trans ?_)
  linarith

/-- **The short search.** -/
theorem count_short (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S)
    (T r : Time) (y : ℤ) (h R : ℝ), 1 ≤ R → r ≤ T → (T:ℝ) - r ≤ 2 * R →
      winnerMoment X T r y j h ≤ ENNReal.ofReal (C * R ^ j) := by
  set C₁ : ℝ := 3 * 122 ^ j * j.factorial with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hs : (1:ℝ) ≤ 61 ^ j := one_le_pow₀ (by norm_num)
  refine ⟨61 ^ j + C₁ * 2,by linarith,fun S _ X T r y h R hR hr hT => ?_⟩
  let ρ : ℕ → ℝ := fun k => R * 2 ^ k
  have hρ : ∀ k, 1 ≤ ρ k := fun k => one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ one_le_two)
  have hρ' : ∀ k, R ≤ ρ k := fun k =>
    le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
  choose V mV pV tV using fun k => calm_one X (hρ k) hr (by linarith [hρ' k]) y
  have mc := Cell.clocks_meas X.clocks
  -- the chance of a failure at the radius ρ k pays for the power of the next radius
  have pay : ∀ k : ℕ, (61 * ρ (k+1)) ^ j * (3 * Real.exp (-(3 * ρ k))) ≤ C₁ * (1/2) ^ k := by
    intro k
    have e1 : ρ (k+1) = 2 * ρ k := by simp only [ρ, pow_succ]; ring
    have p0 : 0 ≤ ρ k := by linarith [hρ k]
    have e2 : (ρ k) ^ j ≤ j.factorial * Real.exp (ρ k) := by
      have := Real.pow_div_factorial_le_exp (ρ k) p0 j
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    have e3 : Real.exp (-(2 * ρ k)) ≤ (1/2) ^ k := by
      have h1 : (k:ℝ) ≤ 2 * ρ k := by
        have : (k:ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
        have : (2:ℝ) ^ k ≤ ρ k := le_mul_of_one_le_left (by positivity) hR
        linarith
      have h2 : Real.exp (-1) ≤ 1/2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1:ℝ)])
      calc Real.exp (-(2 * ρ k)) ≤ Real.exp (k * (-1)) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (-1) ^ k := Real.exp_natCast_mul _ _
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) h2 k
    calc _ = 3 * 122 ^ j * (ρ k ^ j * Real.exp (-(3 * ρ k))) := by
          rw [e1, show 61 * (2 * ρ k) = 122 * ρ k by ring, mul_pow]; ring
      _ ≤ 3 * 122 ^ j * ((j.factorial * Real.exp (ρ k)) * Real.exp (-(3 * ρ k))) := by gcongr
      _ = C₁ * Real.exp (-(2 * ρ k)) := by
          rw [hC₁, mul_assoc (j.factorial : ℝ), ← Real.exp_add]
          ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left e3 hC₁0
  have fin : ∑' k, X.law {ω | clocksOf X.N X.B ω ∈ V k} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal 6) ENNReal.ofReal_ne_top ?_
    calc _ ≤ ∑' k : ℕ, ENNReal.ofReal (3 * (1/2) ^ k) := by
          refine tsum_le_tsum fun k => (pV k).trans (ENNReal.ofReal_le_ofReal ?_)
          have h1 : (k:ℝ) ≤ 3 * ρ k := by
            have : (k:ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
            have : (2:ℝ) ^ k ≤ ρ k := le_mul_of_one_le_left (by positivity) hR
            linarith
          have h2 : Real.exp (-1) ≤ 1/2 := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1:ℝ)])
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          calc Real.exp (-(3 * ρ k)) ≤ Real.exp (k * (-1)) := Real.exp_le_exp.2 (by linarith)
            _ = Real.exp (-1) ^ k := Real.exp_natCast_mul _ _
            _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) h2 k
      _ = ENNReal.ofReal 6 := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            (summable_geometric_two.mul_left 3), tsum_mul_left, tsum_geometric_two]
          norm_num
  have point : ∀ᵐ ω ∂X.law, winCount X T r y h (clocksOf X.N X.B ω) ^ j ≤
      ENNReal.ofReal ((61 * R) ^ j) + ∑' k, {ω | clocksOf X.N X.B ω ∈ V k}.indicator
        (fun _ => ENNReal.ofReal ((61 * ρ (k+1)) ^ j)) ω := by
    classical
    filter_upwards [fields_good X, site_reads X, ae_all_iff.2 tV, ae_eventually_notMem fin]
      with ω hg read ht hf
    obtain ⟨k₀,hk₀⟩ := hf.exists
    have ex : ∃ k, clocksOf X.N X.B ω ∉ V k := ⟨k₀,hk₀⟩
    have big := short_count X (hρ _) hr y h hg.1 read (ht _ (Nat.find_spec ex))
    have big' := (pow_le_pow_left₀ zero_le big j).trans_eq
      (ENNReal.ofReal_pow (by linarith [hρ (Nat.find ex)]) j).symm
    refine big'.trans ?_
    rcases hk : Nat.find ex with _ | k
    · refine le_trans (le_of_eq ?_) le_self_add
      simp only [ρ, pow_zero, mul_one]
    · have hin : clocksOf X.N X.B ω ∈ V k := by
        by_contra hno
        exact absurd (Nat.find_min' ex hno) (by omega)
      refine le_trans ?_ (le_add_self.trans' (le_tsum _ k))
      rw [indicator_of_mem (show ω ∈ {ω | clocksOf X.N X.B ω ∈ V k} from hin)]
  rw [← winCount_moment X hr]
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal ((61 * R) ^ j) + ∑' k, {ω | clocksOf X.N X.B ω ∈ V k}.indicator
          (fun _ => ENNReal.ofReal ((61 * ρ (k+1)) ^ j)) ω) ∂X.law := lintegral_mono_ae point
    _ = ENNReal.ofReal ((61 * R) ^ j) + ∑' k, ENNReal.ofReal ((61 * ρ (k+1)) ^ j) *
          X.law {ω | clocksOf X.N X.B ω ∈ V k} := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum (f := fun k => {ω | clocksOf X.N X.B ω ∈ V k}.indicator
            (fun _ => ENNReal.ofReal ((61 * ρ (k+1)) ^ j)))
            fun k => (measurable_const.indicator (mc (mV k))).aemeasurable]
        congr 1
        exact tsum_congr fun k => lintegral_indicator_const (mc (mV k)) _
    _ ≤ ENNReal.ofReal ((61 * R) ^ j) + ∑' k : ℕ, ENNReal.ofReal (C₁ * (1/2) ^ k) := by
        refine add_le_add le_rfl (tsum_le_tsum fun k => ?_)
        refine (mul_le_mul_right (pV k) _).trans ?_
        rw [← ENNReal.ofReal_mul (by have := hρ (k+1); positivity)]
        exact ENNReal.ofReal_le_ofReal (pay k)
    _ = ENNReal.ofReal ((61 * R) ^ j + C₁ * 2) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          (summable_geometric_two.mul_left C₁), tsum_mul_left, tsum_geometric_two,
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : (1:ℝ) ≤ R ^ j := one_le_pow₀ hR
        rw [mul_pow, add_mul]
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) this)

end TetrominoDeposition.Mix
