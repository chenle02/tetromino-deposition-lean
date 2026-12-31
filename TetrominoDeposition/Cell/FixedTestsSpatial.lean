/-
Le Chen. FixedTests step 1: the second (spatial) test. The positive part of the centered
score over the sites |i| ≤ K/h is at most the centered score at zero plus the spatial
oscillation of radius n = ⌈K/h⌉ (proved `spatialOscillation` with `FlatSpatialMoments`, at
ages t ≥ 1). Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTestsMean
public import TetrominoDeposition.Cell.SpatialOscillationTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.FixedTests

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits}

/-- The sites of the test, as a finite set. -/
def sites (r : ℝ) : Finset ℤ := (Gaussian.radius ⌈r⌉₊).filter fun i => |(i:ℝ)| ≤ r

lemma sites_coe {r : ℝ} : (sites r : Set ℤ) = {i : ℤ | |(i:ℝ)| ≤ r} := by
  ext i
  simp only [sites, Finset.coe_filter, Gaussian.radius, Finset.mem_Icc, mem_ofPred_eq,
    and_iff_right_iff_imp]
  intro hi
  have h1 : |(i:ℝ)| ≤ (⌈r⌉₊ : ℝ) := hi.trans (Nat.le_ceil r)
  have h2 : |i| ≤ (⌈r⌉₊ : ℤ) := by exact_mod_cast h1
  exact abs_le.1 h2

lemma sites_nonempty {r : ℝ} (hr : 0 ≤ r) : (sites r).Nonempty :=
  ⟨0, by simp [sites, Gaussian.radius, hr]⟩

lemma aem_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AEMeasurable (f i) P) : AEMeasurable (s.sup' hs f) P :=
  Finset.sup'_induction (p := fun g : Ω → ℝ => AEMeasurable g P) hs f
    (fun _ h₁ _ h₂ => h₁.sup h₂) hf

omit [MeasurableSpace Ω] in
/-- The quantity Y of the second test, as a finite maximum. -/
lemma testMax_eq (S : ℤ → Ω → ℝ) (c r : ℝ) (hr : 0 ≤ r) (ω : Ω) :
    sSup ((fun i : ℤ => max (S i ω - c) 0) '' {i : ℤ | |(i:ℝ)| ≤ r}) =
      (sites r).sup' (sites_nonempty hr) (fun i ω => max (S i ω - c) 0) ω := by
  rw [Finset.sup'_apply, Finset.sup'_eq_csSup_image, sites_coe]

omit [MeasurableSpace Ω] in
lemma osc_nonneg (n : ℕ) (X : ℤ → ℝ) : 0 ≤ Gaussian.oscillation n 0 X :=
  (abs_nonneg _).trans (Finset.le_sup' (fun i => |X (0 + i) - X 0|)
    (show (0:ℤ) ∈ Gaussian.radius n by simp [Gaussian.radius]))

/-- Pointwise: Y ≤ |S 0 − c| + oscillation. -/
lemma testMax_le (X : ℤ → ℝ) (c r : ℝ) (hr : 0 ≤ r) :
    (sites r).sup' (sites_nonempty hr) (fun i => max (X i - c) 0) ≤
      |X 0 - c| + Gaussian.oscillation ⌈r⌉₊ 0 X := by
  refine Finset.sup'_le _ _ fun i hi => max_le ?_
    (add_nonneg (abs_nonneg _) (osc_nonneg _ X))
  have hmem : i ∈ Gaussian.radius ⌈r⌉₊ := (Finset.mem_filter.1 hi).1
  have ho : |X (0 + i) - X 0| ≤ Gaussian.oscillation ⌈r⌉₊ 0 X :=
    Finset.le_sup' (fun i => |X (0 + i) - X 0|) hmem
  rw [zero_add] at ho
  have := le_abs_self (X i - X 0)
  have := le_abs_self (X 0 - c)
  linarith

/-- The second test. Inputs: the centered score at zero in L² with norm at
most A, and the oscillation of radius n in L² with second moment at most C n
(from `spatialOscillation`). Then Y² is integrable with mean at most
2 A² + 2 C ⌈r⌉. -/
lemma test_two (t : Time) (c r : ℝ) (hr : 0 ≤ r) {A C : ℝ}
    (hS : ∀ i : ℤ, Integrable (fun ω => scoreFromZero N (marks ∘ M) .output 0 i t ω) P)
    (h0 : MemLp (fun ω => scoreFromZero N (marks ∘ M) .output 0 0 t ω - c) 2 P)
    (hA : (eLpNorm (fun ω => scoreFromZero N (marks ∘ M) .output 0 0 t ω - c) 2 P).toReal ≤ A)
    (hosc : Endgame.Moment P (fun ω => Gaussian.oscillation ⌈r⌉₊ 0
      (fun i => scoreFromZero N (marks ∘ M) .output 0 i t ω)) 2 C (Real.sqrt ⌈r⌉₊)) :
    let S := scoreFromZero N (marks ∘ M) .output
    let Y := fun ω => sSup ((fun i : ℤ => max (S 0 i t ω - c) 0) '' {i : ℤ | |(i:ℝ)| ≤ r})
    Integrable (fun ω => Y ω ^ 2) P ∧ (∫ ω, Y ω ^ 2 ∂P) ≤ 2 * A^2 + 2 * C * ⌈r⌉₊ := by
  intro S Y
  set Z := fun ω => scoreFromZero N (marks ∘ M) .output 0 0 t ω - c
  set O := fun ω => Gaussian.oscillation ⌈r⌉₊ 0
    (fun i => scoreFromZero N (marks ∘ M) .output 0 i t ω)
  have hY : Y = (sites r).sup' (sites_nonempty hr) (fun i ω => max (S 0 i t ω - c) 0) := by
    funext ω; exact testMax_eq (fun i => S 0 i t) c r hr ω
  have hYm : AEMeasurable Y P := by
    rw [hY]
    exact aem_sup' _ fun i _ => ((hS i).aemeasurable.sub_const c).max aemeasurable_const
  have h0mem : (0:ℤ) ∈ sites r := by simp [sites, Gaussian.radius, hr]
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => by
    rw [hY, Finset.sup'_apply]
    exact (le_max_right _ 0).trans
      (Finset.le_sup' (fun i => max (S 0 i t ω - c) 0) h0mem)
  have hYle : ∀ ω, Y ω ≤ |Z ω| + O ω := fun ω => by
    rw [hY, Finset.sup'_apply]
    exact testMax_le (fun i => S 0 i t ω) c r hr
  have iZ : Integrable (fun ω => Z ω ^ 2) P := h0.integrable_sq
  have iO : Integrable (fun ω => O ω ^ 2) P := by
    refine hosc.2.1.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [sq_abs]
  have hsq : ∀ ω, Y ω ^ 2 ≤ 2 * Z ω ^ 2 + 2 * O ω ^ 2 := fun ω => by
    have h1 := hYle ω
    have h2 := hY0 ω
    have h3 : 0 ≤ |Z ω| + O ω := h2.trans h1
    have : Y ω ^ 2 ≤ (|Z ω| + O ω) ^ 2 := pow_le_pow_left₀ h2 h1 2
    nlinarith [sq_abs (Z ω), sq_nonneg (|Z ω| - O ω)]
  have iB : Integrable (fun ω => 2 * Z ω ^ 2 + 2 * O ω ^ 2) P :=
    (iZ.const_mul 2).add (iO.const_mul 2)
  have iY : Integrable (fun ω => Y ω ^ 2) P :=
    iB.mono' (hYm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hsq ω)
  refine ⟨iY, ?_⟩
  have hZ2 : ∫ ω, Z ω ^ 2 ∂P ≤ A ^ 2 := by
    have hn : 0 ≤ ∫ ω, Z ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    rw [l2_eq h0] at hA
    rw [← Real.sq_sqrt hn]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
  have hO2 : ∫ ω, O ω ^ 2 ∂P ≤ C * ⌈r⌉₊ := by
    have h := hosc.2.2
    have e : ∫ ω, |O ω| ^ (2:ℝ) ∂P = ∫ ω, O ω ^ 2 ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp [sq_abs])
    rw [e, Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg _)] at h
    exact h
  calc ∫ ω, Y ω ^ 2 ∂P ≤ ∫ ω, (2 * Z ω ^ 2 + 2 * O ω ^ 2) ∂P := integral_mono iY iB hsq
    _ = 2 * ∫ ω, Z ω ^ 2 ∂P + 2 * ∫ ω, O ω ^ 2 ∂P := by
        rw [integral_add (iZ.const_mul 2) (iO.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * A^2 + 2 * C * ⌈r⌉₊ := by nlinarith

end TetrominoDeposition.Cell.FixedTests
