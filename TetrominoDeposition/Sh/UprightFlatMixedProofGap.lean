/-
Le Chen. T:sh-order, I15a. The initial gap and the sum of forward bonds. Book, Chapter
20. The initial gap bound adapts Sh/FlatComparison/Gap.lean (SQ2 M1).
-/
module

public import TetrominoDeposition.Sh.UprightFlatMixedTarget
public import TetrominoDeposition.Sh.UprightFlatMixedProofPrices
public import TetrominoDeposition.Gaussian.FlatMixedClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.FlatSubtraction

open Graphical Gaussian Gaussian.FlatProof Cell
open Shells.Variables (Scales)

universe u

lemma initial {K : ℕ → ℝ} {C : ℝ} {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {prof : Ω → Profile ℝ}
    {m d k : ℕ} (ho : OscSq.{u} K C)
    (hs : SpatialMoments P prof K) (ha : ∀ i, AEMeasurable (fun ω => prof ω i) P)
    {I : Finset ℤ} (hi : I.Nonempty) {f : ℤ → ℝ}
    (hI : I ⊆ Finset.Icc (-(m : ℤ)) 0) (hf : I.sup' hi f = 0)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : k ≤ d) :
    |∫ ω, (offered I hi f (prof ω) - prof ω 0) * (prof ω (k : ℤ) - prof ω 0) ∂P| ≤
      C * m * √((d : ℝ) / m) := by
  obtain ⟨ha₂,hA⟩ := offered_sq_bound ho P hs ha hi f hm hI hf
  obtain ⟨hb₂,hB⟩ := diff_sq_bound ho P hs ha hd (x := k) (y := 0) (by omega) (by omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let r := √((d : ℝ) / m)
  have hr : 0 < r := by unfold r; positivity
  have he : r^2 * (m:ℝ) = d := by
    rw [show r^2 = (d:ℝ)/m from Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hm'.ne']
  refine (integral_mul_bound' (factor_aesm_offered ha I hi f)
    (factor_aesm_diff ha (k : ℤ) 0) ha₂ hb₂ hA hB hr).trans_eq ?_
  change (r * (C * m) + r⁻¹ * (C * d)) / 2 = C * m * r
  rw [← he]
  field_simp
  ring

/-- Sum one forward bond at a time above d. When k ≤ d the
two square estimates alone give the full √(md) term. -/
lemma sum_bonds {K : ℕ → ℝ} {C E : ℝ} {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {H : Time}
    {m d : ℕ} (ho : OscSq.{u} K C) (hN : Clocks P N)
    (hs : SpatialMoments P (prof N H) K)
    {I : Finset ℤ} (hi : I.Nonempty) {f : ℤ → ℝ}
    (hI : I ⊆ Finset.Icc (-(m : ℤ)) 0) (hf : I.sup' hi f = 0)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hE : 0 ≤ E)
    (sub : ∀ j : ℕ, d ≤ j → j < m → Subtraction P N H I hi f j E)
    (k : ℕ) (hk : k ≤ m) :
    let Z := fun ω => (offered I hi f (prof N H ω) - prof N H ω 0) *
      (prof N H ω k - prof N H ω 0)
    Integrable Z P ∧ |∫ ω, Z ω ∂P| ≤ (m:ℝ) * E + C * m * √((d:ℝ)/m) := by
  let F := prof N H
  let Y := fun ω => offered I hi f (F ω) - F ω 0
  let Z := fun (i : ℕ) ω => Y ω * (F ω i - F ω 0)
  have hmeas : ∀ i, AEMeasurable (fun ω => F ω i) P :=
    (stationarity hN H 0).aemeasurable_snd.eval
  have hsq := (offered_sq_bound ho P hs hmeas hi f hm hI hf).1
  have hZ (i : ℕ) : Integrable (Z i) P :=
    integrable_mul_of_sq (factor_aesm_offered hmeas I hi f)
      (factor_aesm_diff hmeas (i:ℤ) 0) hsq (all_diff_sq_int ho P hs hmeas _ _)
  have inc (j : ℕ) (hj : d ≤ j) (hjm : j < m) :
      |(∫ ω, Z (j+1) ω ∂P) - (∫ ω, Z j ω ∂P)| ≤ E := by
    obtain ⟨_, he, hb⟩ := sub j hj hjm
    rw [← integral_sub (hZ (j+1)) (hZ j)]
    have step : (fun ω => Z (j+1) ω - Z j ω) =
        (fun ω => Y ω * (F ω ((j:ℤ)+1) - F ω j)) := by
      funext ω
      simp only [Z, Nat.cast_add, Nat.cast_one]
      ring
    rw [step]
    exact (congrArg abs he.symm).trans_le hb
  let R := C * m * √((d:ℝ)/m)
  have small (i : ℕ) (h : i ≤ d) : |∫ ω, Z i ω ∂P| ≤ (i:ℝ) * E + R :=
    (initial P ho hs hmeas hi hI hf hm hd h).trans (le_add_of_nonneg_left (by positivity))
  have bound : |∫ ω, Z k ω ∂P| ≤ (k:ℝ) * E + R := by
    induction k with
    | zero => exact small 0 (Nat.zero_le _)
    | succ j ih =>
      by_cases h : j+1 ≤ d
      · exact small _ h
      have hstep := inc j (by omega) (by omega)
      have hprev := ih (by omega)
      have hdiff := abs_sub_abs_le_abs_sub (∫ ω, Z (j+1) ω ∂P) (∫ ω, Z j ω ∂P)
      rw [Nat.cast_succ]
      linarith only [hstep, hprev, hdiff]
  exact ⟨hZ k, bound.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hE) _)⟩

end TetrominoDeposition.Sh.Upright.FlatSubtraction
