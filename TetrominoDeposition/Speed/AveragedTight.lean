/-
Le Chen. Tightness of the time-averaged laws μ_T, uniformly in T. A pinned profile whose
gradients satisfy |grad P j| ≤ b(|j|) lies in a compact box; outside it some gradient on [-n,
n] exceeds the Markov level for ε/2^(n+1), which has probability at most ε/2^(n+1) at every
age (`exceed_le`, the bound behind `AverageTight`). Book, Chapter 14 (M8, M9).
-/
module

public import TetrominoDeposition.Speed.AveragedLaw
public import TetrominoDeposition.Speed.AverageMarkov

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

lemma pos_bound {P : Profile ℝ} (h0 : P 0 = 0) {b : ℕ → ℝ}
    (hb : ∀ j, |grad P j| ≤ b j.natAbs) (n : ℕ) :
    |P n| ≤ ∑ k ∈ Finset.range n, b k := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have e : P ((n+1 : ℕ) : ℤ) = P n + grad P n := by
      rw [Nat.cast_succ]; unfold grad; ring
    have hg := hb n
    rw [Int.natAbs_natCast] at hg
    rw [e, Finset.sum_range_succ]
    exact (abs_add_le _ _).trans (add_le_add ih hg)

lemma neg_bound {P : Profile ℝ} (h0 : P 0 = 0) {b : ℕ → ℝ}
    (hb : ∀ j, |grad P j| ≤ b j.natAbs) (n : ℕ) :
    |P (-(n:ℤ))| ≤ ∑ k ∈ Finset.range n, b (k+1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have e1 : (-((n+1 : ℕ) : ℤ)) = -(n:ℤ) - 1 := by push_cast; ring
    have e2 : -(n:ℤ) - 1 + 1 = -(n:ℤ) := by ring
    have e3 : (-(n:ℤ) - 1).natAbs = n + 1 := by omega
    have hg := hb (-(n:ℤ) - 1)
    rw [e3] at hg
    have e : P (-(n:ℤ) - 1) = P (-(n:ℤ)) - grad P (-(n:ℤ) - 1) := by
      unfold grad; rw [e2]; ring
    rw [e1, e, Finset.sum_range_succ]
    have h := abs_add_le (P (-(n:ℤ))) (-grad P (-(n:ℤ) - 1))
    rw [abs_neg, ← sub_eq_add_neg] at h
    exact h.trans (add_le_add ih hg)

/-- The bound on every coordinate. -/
def boxBound (b : ℕ → ℝ) (i : ℤ) : ℝ := ∑ k ∈ Finset.range (i.natAbs + 1), b k

lemma coord_bound {P : Profile ℝ} (h0 : P 0 = 0) {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k)
    (hb : ∀ j, |grad P j| ≤ b j.natAbs) (i : ℤ) : |P i| ≤ boxBound b i := by
  set n := i.natAbs
  have hp : |P n| ≤ boxBound b i := by
    refine (pos_bound h0 hb n).trans ?_
    unfold boxBound
    rw [Finset.sum_range_succ]
    linarith [hb0 n]
  have hm : |P (-(n:ℤ))| ≤ boxBound b i := by
    refine (neg_bound h0 hb n).trans ?_
    unfold boxBound
    rw [Finset.sum_range_succ']
    linarith [hb0 0]
  rcases Int.natAbs_eq i with h | h
  · have e : P i = P (n : ℤ) := by rw [← h]
    rw [e]; exact hp
  · have e : P i = P (-(n : ℤ)) := by rw [← h]
    rw [e]; exact hm

/-- Pinned profiles with gradients bounded site by site. -/
def boxSet (b : ℕ → ℝ) : Set (Profile ℝ) :=
  {P | P 0 = 0} ∩ ⋂ j : ℤ, {P | |grad P j| ≤ b j.natAbs}

lemma boxSet_compact {b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k) : IsCompact (boxSet b) := by
  have hcl : IsClosed (boxSet b) := by
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_iInter fun j => isClosed_le ?_ continuous_const)
    exact continuous_abs.comp ((continuous_apply (j+1)).sub (continuous_apply j))
  refine (isCompact_univ_pi fun i => isCompact_Icc (a := -boxBound b i)
    (b := boxBound b i)).of_isClosed_subset hcl ?_
  intro P hP
  rw [mem_univ_pi]
  intro i
  exact abs_le.1 (coord_bound hP.1 hb0 (fun j => mem_iInter.1 hP.2 j) i)

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

lemma exceed_ae (u K : ℝ) (J : Finset ℤ) (t : ℝ) :
    X.law (exceed X u K J t) = X.law {ω | ∃ i ∈ J, K < |X.gradient 0 t u i ω|} := by
  refine measure_congr ?_
  filter_upwards [search_event X.clocks.1] with ω hω
  simp only [exceed, gradient_eq_gradFlow X hω.1 hω.2]
  rfl

/-- The time-averaged laws are tight, uniformly in T. -/
theorem avg_tight (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (Profile ℝ), IsCompact K ∧ ∀ T, 0 < T → avgLaw X u T Kᶜ ≤ ENNReal.ofReal ε := by
  haveI := X.prob
  set B := gradBound X.α u
  have hB : 0 ≤ B := gradBound_nonneg X.pos u
  set e : ℕ → ℝ := fun n => ε / 2 / 2 ^ n with he_def
  have he (n : ℕ) : 0 < e n := by positivity
  set J : ℕ → Finset ℤ := fun n => Finset.Icc (-(n:ℤ)) n
  set L : ℕ → ℝ := fun n => (J n).card * B / e n + 1 with hL_def
  have hL (n : ℕ) : 0 < L n := by positivity
  have hLe (n : ℕ) : (J n).card * B / L n ≤ e n := by
    rw [div_le_iff₀ (hL n), hL_def, mul_add, mul_div_cancel₀ _ (he n).ne', mul_one]
    linarith [he n]
  have hexceed (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
      X.law (exceed X u (L n) (J n) t) ≤ ENNReal.ofReal (e n) := by
    rw [exceed_ae, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((exceed_le X u (J n) (hL n) ht).trans (hLe n))
  set b : ℕ → ℝ := fun n => L n + |u|
  have hb0 (k : ℕ) : 0 ≤ b k := by have := hL k; positivity
  have hcov (t : ℝ) : ∀ᵐ ω ∂X.law, (boxSet b)ᶜ.indicator 1 (slopeProfile X u t ω) ≤
      ∑' n, (exceed X u (L n) (J n) t).indicator (1 : Ω → ℝ≥0∞) ω := by
    filter_upwards [search_event X.clocks.1] with ω hω
    by_cases hin : slopeProfile X u t ω ∈ boxSet b
    · rw [indicator_of_notMem (notMem_compl_iff.2 hin)]
      exact zero_le
    · rw [indicator_of_mem (mem_compl hin)]
      have hj : ∃ j : ℤ, b j.natAbs < |grad (slopeProfile X u t ω) j| := by
        by_contra hcon
        exact hin ⟨slopeProfile_zero X u t ω, mem_iInter.2 fun j =>
          le_of_not_gt fun h => hcon ⟨j, h⟩⟩
      obtain ⟨j, hj⟩ := hj
      have hmem : ω ∈ exceed X u (L j.natAbs) (J j.natAbs) t := by
        refine ⟨j, ?_, ?_⟩
        · simp only [J, Finset.mem_Icc]
          omega
        · rw [grad_slopeProfile, gradient_eq_gradFlow X hω.1 hω.2] at hj
          have h := abs_add_le (gradFlow X u t j ω) (-u)
          rw [abs_neg, ← sub_eq_add_neg] at h
          simp only [b] at hj
          linarith
      calc (1 : Profile ℝ → ℝ≥0∞) (slopeProfile X u t ω)
          = (exceed X u (L j.natAbs) (J j.natAbs) t).indicator (1 : Ω → ℝ≥0∞) ω := by
            rw [indicator_of_mem hmem]; rfl
        _ ≤ _ := le_tsum (fun n =>
            (exceed X u (L n) (J n) t).indicator (1 : Ω → ℝ≥0∞) ω) j.natAbs
  refine ⟨boxSet b, boxSet_compact hb0, fun T hT => ?_⟩
  have hinner : ∀ t ∈ Icc (0:ℝ) T, ∫⁻ ω, (boxSet b)ᶜ.indicator 1 (slopeProfile X u t ω) ∂X.law ≤
      ENNReal.ofReal ε := by
    intro t ht
    calc _ ≤ ∫⁻ ω, ∑' n, (exceed X u (L n) (J n) t).indicator (1 : Ω → ℝ≥0∞) ω ∂X.law :=
          lintegral_mono_ae (hcov t)
      _ = ∑' n, X.law (exceed X u (L n) (J n) t) := by
          rw [lintegral_tsum fun n =>
            (measurable_one.indicator (exceed_measurable X u _ _ t)).aemeasurable]
          congr 1
          funext n
          exact lintegral_indicator_one (exceed_measurable X u _ _ t)
      _ ≤ ∑' n, ENNReal.ofReal (e n) := tsum_le_tsum fun n => hexceed n ht.1
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (he n).le) (summable_geometric_two' ε),
            tsum_geometric_two']
  have hm : MeasurableSet (boxSet b)ᶜ := (boxSet_compact hb0).isClosed.measurableSet.compl
  rw [← lintegral_indicator_one hm, avg_lintegral X u T (measurable_one.indicator hm)]
  calc ENNReal.ofReal T⁻¹ * ∫⁻ t in Icc 0 T, ∫⁻ ω, (boxSet b)ᶜ.indicator 1
        (slopeProfile X u t ω) ∂X.law
      ≤ ENNReal.ofReal T⁻¹ * ∫⁻ _ in Icc 0 T, ENNReal.ofReal ε :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Icc hinner) _
    _ = ENNReal.ofReal ε := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm (ENNReal.ofReal ε),
          ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hT.le), inv_mul_cancel₀ hT.ne',
          ENNReal.ofReal_one, one_mul]

end TetrominoDeposition.Speed
