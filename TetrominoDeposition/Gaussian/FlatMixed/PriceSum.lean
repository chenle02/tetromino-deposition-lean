/-
Le Chen. Price identities and integer telescoping for G02. Subtracts the
individual E:tt-price identities (`FlatSide.Prices`) of the translated
experiment and the reference singleton, translates the profile by
`score_field_law`, telescopes in the cut, and sums `x_diff_bound`.
-/
module

public import TetrominoDeposition.Gaussian.FlatMixed.Moments
public import TetrominoDeposition.Gaussian.FlatMixed.Experiment
public import TetrominoDeposition.Gaussian.FlatMixed.Exchange
import TetrominoDeposition.Gaussian.FlatMixed.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

universe u

namespace TetrominoDeposition.Gaussian

open Graphical Cell Endgame

namespace FlatProof

lemma sup'_shift_image (I : Finset ℤ) (hI : I.Nonempty) (f : ℤ → ℝ) (t : ℤ) :
    (I.image (fun i => i - t)).sup' (hI.image _) (fun a => f (a + t)) = I.sup' hI f := by
  rw [Finset.sup'_image]
  congr 1
  funext i
  simp only [Function.comp_apply, sub_add_cancel]

lemma sub_sq_bound_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u v : Ω → ℝ}
    {A B : ℝ}
    (huA : AEStronglyMeasurable u P) (hvA : AEStronglyMeasurable v P)
    (hu2 : Integrable (fun ω => (u ω) ^ 2) P) (hv2 : Integrable (fun ω => (v ω) ^ 2) P)
    (hAu : (∫ ω, (u ω) ^ 2 ∂P) ≤ A) (hBv : (∫ ω, (v ω) ^ 2 ∂P) ≤ B) :
    Integrable (fun ω => (u ω - v ω) ^ 2) P ∧
      (∫ ω, (u ω - v ω) ^ 2 ∂P) ≤ 2 * (A + B) := by
  have hmaj : Integrable (fun ω => 2 * ((u ω) ^ 2 + (v ω) ^ 2)) P := (hu2.add hv2).const_mul 2
  have hpt : ∀ ω, (u ω - v ω) ^ 2 ≤ 2 * ((u ω) ^ 2 + (v ω) ^ 2) := by
    intro ω
    nlinarith [sq_nonneg (u ω + v ω)]
  have hDmeas : AEStronglyMeasurable (fun ω => (u ω - v ω) ^ 2) P := by
    have h1 : AEStronglyMeasurable (fun ω => u ω - v ω) P := by exact huA.sub hvA
    have h2 := h1.mul h1
    convert h2 using 1
    funext ω
    simp [pow_two]
  have hint : Integrable (fun ω => (u ω - v ω) ^ 2) P := by
    refine hmaj.mono' hDmeas (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt ω
  refine ⟨hint, ?_⟩
  calc (∫ ω, (u ω - v ω) ^ 2 ∂P) ≤ ∫ ω, 2 * ((u ω) ^ 2 + (v ω) ^ 2) ∂P := integral_mono hint hmaj hpt
    _ = 2 * ((∫ ω, (u ω) ^ 2 ∂P) + ∫ ω, (v ω) ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add hu2 hv2]
    _ ≤ 2 * (A + B) := mul_le_mul_of_nonneg_left (add_le_add hAu hBv) (by norm_num)

/-- Square integrability and bound for `(offered A f Y − Y c)²` at any cut
`c` inside `[−R, R]` and offered set inside `[−R, 0]` with normalized offers. -/
lemma offered_cut_sq_bound {K : ℕ → ℝ} {C : ℝ} (hosq : OscSq.{u} K C)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {prof : Ω → Profile ℝ} (hsp : SpatialMoments P prof K)
    (hmeas : ∀ i : ℤ, AEMeasurable (fun ω => prof ω i) P)
    {A : Finset ℤ} (hA : A.Nonempty) (f : ℤ → ℝ) {R : ℕ} (hR : 1 ≤ R)
    (hsub0 : A ⊆ Finset.Icc (-(R : ℤ)) 0) (hf : A.sup' hA f = 0)
    {c : ℤ} (hc : -(R : ℤ) ≤ c ∧ c ≤ (R : ℤ)) :
    Integrable (fun ω => (offered A hA f (prof ω) - prof ω c) ^ 2) P ∧
      (∫ ω, (offered A hA f (prof ω) - prof ω c) ^ 2 ∂P) ≤ 2 * (C * (R : ℝ) + C * (R : ℝ)) := by
  have hleft := offered_sq_bound hosq P hsp hmeas hA f hR hsub0 hf
  have hcut := diff_sq_bound hosq P hsp hmeas hR (x := c) (y := 0)
    (by omega) (by omega)
  have hgen := sub_sq_bound_gen
    (u := fun ω => offered A hA f (prof ω) - prof ω 0)
    (v := fun ω => prof ω c - prof ω 0)
    (by
      have hoff : AEMeasurable (fun ω => offered A hA f (prof ω)) P :=
        (offered_measurable hA f).comp_aemeasurable (AEMeasurable.of_eval hmeas)
      have hsub := hoff.sub (hmeas 0)
      exact hsub.aestronglyMeasurable)
    (by
      have hsub := (hmeas c).sub (hmeas 0)
      exact hsub.aestronglyMeasurable)
    hleft.1 hcut.1 hleft.2 hcut.2
  have heq : ∀ ω, (offered A hA f (prof ω) - prof ω c) ^ 2 =
      ((offered A hA f (prof ω) - prof ω 0) - (prof ω c - prof ω 0)) ^ 2 := by
    intro ω
    ring
  simpa only [heq] using hgen

lemma offered_sup'_shift_zero (I : Finset ℤ) (hI : I.Nonempty) (f : ℤ → ℝ) (t : ℤ)
    (hf : I.sup' hI f = 0) :
    (I.image (fun i => i - t)).sup' (hI.image _) (fun a => f (a + t)) = 0 := by
  rw [sup'_shift_image]
  exact hf

lemma sq_prof_meas {A : Finset ℤ}
    (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ) :
    Measurable (fun Y : Profile ℝ => (offered A hA f Y - Y j) ^ 2) := by
  have h1 : Measurable (fun Y : Profile ℝ => offered A hA f Y - Y j) :=
    (offered_measurable hA f).sub (measurable_pi_apply j)
  have h2 := h1.mul h1
  convert h2 using 1
  funext Y
  simp [pow_two]


lemma offered_ae_of_prof_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {prof : Ω → Profile ℝ} (hprof : ∀ i, AEMeasurable (fun ω => prof ω i) P)
    {A : Finset ℤ} (hA : A.Nonempty) (f : ℤ → ℝ) :
    AEMeasurable (fun ω => offered A hA f (prof ω)) P :=
  (offered_measurable hA f).comp_aemeasurable (AEMeasurable.of_eval hprof)

lemma all_diff_sq_int {K : ℕ → ℝ} {C : ℝ} (hosq : OscSq.{u} K C)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {prof : Ω → Profile ℝ} (hsp : SpatialMoments P prof K)
    (hmeas : ∀ i : ℤ, AEMeasurable (fun ω => prof ω i) P) :
    ∀ x y : ℤ, Integrable (fun ω => (prof ω x - prof ω y) ^ 2) P := by
  intro x y
  have hax : (0 : ℤ) ≤ |x| := abs_nonneg x
  have hay : (0 : ℤ) ≤ |y| := abs_nonneg y
  have hx1 : -|x| ≤ x := neg_abs_le x
  have hx2 : x ≤ |x| := le_abs_self x
  have hy1 : -|y| ≤ y := neg_abs_le y
  have hy2 : y ≤ |y| := le_abs_self y
  have hE : (0 : ℤ) ≤ |x| + |y| + 1 := by linarith
  set R : ℕ := (|x| + |y| + 1).toNat with hRdef
  have hRc : (R : ℤ) = |x| + |y| + 1 := Int.toNat_of_nonneg hE
  have hR1 : 1 ≤ R := by omega
  exact (diff_sq_bound hosq P hsp hmeas hR1 (x := x) (y := y) (by omega) (by omega)).1

lemma all_offered_cut_sq_int {K : ℕ → ℝ} {C : ℝ} (hosq : OscSq.{u} K C)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {prof : Ω → Profile ℝ} (hsp : SpatialMoments P prof K)
    (hmeas : ∀ i : ℤ, AEMeasurable (fun ω => prof ω i) P)
    {A : Finset ℤ} (hA : A.Nonempty) (f : ℤ → ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hsub : A ⊆ Finset.Icc (-(m : ℤ)) 0) (hf : A.sup' hA f = 0) :
    ∀ c : ℤ, Integrable (fun ω => (offered A hA f (prof ω) - prof ω c) ^ 2) P := by
  intro c
  have hmz : (0 : ℤ) ≤ (m : ℤ) := by positivity
  have hac : (0 : ℤ) ≤ |c| := abs_nonneg c
  have hc1 : -|c| ≤ c := neg_abs_le c
  have hc2 : c ≤ |c| := le_abs_self c
  have hE : (0 : ℤ) ≤ (m : ℤ) + |c| + 1 := by linarith
  set R : ℕ := ((m : ℤ) + |c| + 1).toNat with hRdef
  have hRc : (R : ℤ) = (m : ℤ) + |c| + 1 := Int.toNat_of_nonneg hE
  have hR1 : 1 ≤ R := by omega
  have hsubR : A ⊆ Finset.Icc (-(R : ℤ)) 0 := by
    intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp (hsub hb)
    rw [Finset.mem_Icc]
    omega
  have hc : -(R : ℤ) ≤ c ∧ c ≤ (R : ℤ) := by omega
  exact (offered_cut_sq_bound hosq P hsp hmeas hA f hR1 hsubR hf hc).1

lemma psi_meas {A : Finset ℤ} (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ) :
    Measurable (fun Y : Profile ℝ => (1 / 2 : ℝ) * ((offered A hA f Y - Y (j + 1)) ^ 2 -
      (offered A hA f Y - Y j) ^ 2)) := by
  have h1 := sq_prof_meas hA f (j + 1)
  have h2 := sq_prof_meas hA f j
  have hsub := h1.sub h2
  have hmul := (measurable_const : Measurable (fun _ : Profile ℝ => (1 / 2 : ℝ))).mul hsub
  exact hmul

/-- Single translated experiment price written at the original list `I`,
offers `f` and integer cut `j`. `hz` is the `Prices` identity at the
translated list and cut parameter `j'`. -/
lemma left_price_translated {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {prof : Ω → Profile ℝ}
    (_hprof_ae : ∀ i, AEMeasurable (fun ω => prof ω i) P)
    {m : ℕ} (hSQ : ∀ (A : Finset ℤ) (hA : A.Nonempty), A ⊆ Finset.Icc (-(m : ℤ)) 0 →
      ∀ (f : ℤ → ℝ), A.sup' hA f = 0 → ∀ (c : ℤ),
        Integrable (fun ω => (offered A hA f (prof ω) - prof ω c) ^ 2) P)
    {I : Finset ℤ} (hI : I.Nonempty) {f : ℤ → ℝ} {t : ℤ} {j j' : ℤ}
    (hsubAsh : I.image (fun i => i - t) ⊆ Finset.Icc (-(m : ℤ)) 0)
    (hf_sh : (I.image (fun i => i - t)).sup' (hI.image _) (fun a => f (a + t)) = 0)
    (hsubI : I ⊆ Finset.Icc (-(m : ℤ)) 0) (hfI : I.sup' hI f = 0)
    (hj' : j' = j - t) {It : Ordered.Table} {ρ Nreal : ℝ} {n : ℕ}
    (hz : (It n Nreal ρ (FlatSide.experiment (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) j')).x =
      (1 / 2 : ℝ) * ((∫ ω, (offered (I.image (fun i => i - t)) (hI.image _)
          (fun a => f (a + t)) (prof ω) - prof ω (j' + 1)) ^ 2 ∂P) -
        (∫ ω, (offered (I.image (fun i => i - t)) (hI.image _)
          (fun a => f (a + t)) (prof ω) - prof ω j') ^ 2 ∂P)))
    (hIdent : IdentDistrib (fun ω a => prof ω (a + t)) (fun ω a => prof ω a) P P) :
    (It n Nreal ρ (FlatSide.experiment (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) j')).x =
      ∫ ω, (1 / 2 : ℝ) * ((offered I hI f (prof ω) - prof ω (j + 1)) ^ 2 -
        (offered I hI f (prof ω) - prof ω j) ^ 2) ∂P := by
  have hs1 := hSQ _ (hI.image _) hsubAsh _ hf_sh (j' + 1)
  have hs2 := hSQ _ (hI.image _) hsubAsh _ hf_sh j'
  have ht1 := hSQ I hI hsubI f hfI (j + 1)
  have ht2 := hSQ I hI hsubI f hfI j
  have hΨm : Measurable (fun Y : Profile ℝ => (1 / 2 : ℝ) *
      ((offered (I.image (fun i => i - t)) (hI.image _) (fun a => f (a + t)) Y - Y (j' + 1)) ^ 2 -
        (offered (I.image (fun i => i - t)) (hI.image _) (fun a => f (a + t)) Y - Y j') ^ 2)) :=
    psi_meas _ _ _
  have hInt := (hIdent.comp hΨm).integral_eq
  simp only [Function.comp_def] at hInt
  have hpointL : ∀ ω : Ω, (fun Y : Profile ℝ => (1 / 2 : ℝ) *
      ((offered (I.image (fun i => i - t)) (hI.image _) (fun a => f (a + t)) Y - Y (j' + 1)) ^ 2 -
        (offered (I.image (fun i => i - t)) (hI.image _) (fun a => f (a + t)) Y - Y j') ^ 2))
      (fun a => prof ω (a + t)) =
      (1 / 2 : ℝ) * ((offered I hI f (prof ω) - prof ω (j + 1)) ^ 2 -
        (offered I hI f (prof ω) - prof ω j) ^ 2) := by
    intro ω
    simp only []
    have hoff := offered_shift_image I hI f t (prof ω)
    rw [hoff]
    have hi1 : j' + 1 + t = j + 1 := by omega
    have hi2 : j' + t = j := by omega
    rw [hi1, hi2]
  have hpointR : ∀ ω : Ω, (fun Y : Profile ℝ => (1 / 2 : ℝ) *
      ((offered (I.image (fun i => i - t)) (hI.image _) (fun a => f (a + t)) Y - Y (j' + 1)) ^ 2 -
        (offered (I.image (fun i => i - t)) (hI.image _) (fun a => f (a + t)) Y - Y j') ^ 2))
      (fun a => prof ω a) =
      (1 / 2 : ℝ) * ((offered (I.image (fun i => i - t)) (hI.image _)
          (fun a => f (a + t)) (prof ω) - prof ω (j' + 1)) ^ 2 -
        (offered (I.image (fun i => i - t)) (hI.image _)
          (fun a => f (a + t)) (prof ω) - prof ω j') ^ 2) := by
    intro ω
    rfl
  have hcombL : (1 / 2 : ℝ) * ((∫ ω, (offered (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) (prof ω) - prof ω (j' + 1)) ^ 2 ∂P) -
      (∫ ω, (offered (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) (prof ω) - prof ω j') ^ 2 ∂P)) =
      ∫ ω, (1 / 2 : ℝ) * ((offered (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) (prof ω) - prof ω (j' + 1)) ^ 2 -
        (offered (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) (prof ω) - prof ω j') ^ 2) ∂P := by
    rw [integral_const_mul, integral_sub hs1 hs2]
  have hcombT : (1 / 2 : ℝ) * ((∫ ω, (offered I hI f (prof ω) - prof ω (j + 1)) ^ 2 ∂P) -
      (∫ ω, (offered I hI f (prof ω) - prof ω j) ^ 2 ∂P)) =
      ∫ ω, (1 / 2 : ℝ) * ((offered I hI f (prof ω) - prof ω (j + 1)) ^ 2 -
        (offered I hI f (prof ω) - prof ω j) ^ 2) ∂P := by
    rw [integral_const_mul, integral_sub ht1 ht2]
  calc (It n Nreal ρ (FlatSide.experiment (I.image (fun i => i - t)) (hI.image _)
          (fun a => f (a + t)) j')).x
      = ∫ ω, (fun Y : Profile ℝ => (1 / 2 : ℝ) *
          ((offered (I.image (fun i => i - t)) (hI.image _) (fun a => f (a + t)) Y - Y (j' + 1)) ^ 2 -
            (offered (I.image (fun i => i - t)) (hI.image _) (fun a => f (a + t)) Y - Y j') ^ 2))
          (prof ω) ∂P := by
        rw [hz, hcombL]
    _ = ∫ ω, (fun Y : Profile ℝ => (1 / 2 : ℝ) *
          ((offered (I.image (fun i => i - t)) (hI.image _) (fun a => f (a + t)) Y - Y (j' + 1)) ^ 2 -
            (offered (I.image (fun i => i - t)) (hI.image _) (fun a => f (a + t)) Y - Y j') ^ 2))
          (fun a => prof ω (a + t)) ∂P := by
        rw [← hInt]
    _ = ∫ ω, (1 / 2 : ℝ) * ((offered I hI f (prof ω) - prof ω (j + 1)) ^ 2 -
          (offered I hI f (prof ω) - prof ω j) ^ 2) ∂P := by
        exact integral_congr_ae (Eventually.of_forall hpointL)


lemma reference_price_integral {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {prof : Ω → Profile ℝ}
    (hDQ : ∀ x y : ℤ, Integrable (fun ω => (prof ω x - prof ω y) ^ 2) P)
    {j : ℤ} {It : Ordered.Table} {ρ Nreal : ℝ} {n : ℕ}
    (hz : (It n Nreal ρ (FlatSide.experiment {0} (Finset.singleton_nonempty 0)
        (fun _ => 0) j)).x =
      (1 / 2 : ℝ) * ((∫ ω, (offered {0} (Finset.singleton_nonempty 0)
          (fun _ => 0) (prof ω) - prof ω (j + 1)) ^ 2 ∂P) -
        (∫ ω, (offered {0} (Finset.singleton_nonempty 0)
          (fun _ => 0) (prof ω) - prof ω j) ^ 2 ∂P))) :
    (It n Nreal ρ (FlatSide.experiment {0} (Finset.singleton_nonempty 0)
        (fun _ => 0) j)).x =
      ∫ ω, (1 / 2 : ℝ) * ((prof ω 0 - prof ω (j + 1)) ^ 2 -
        (prof ω 0 - prof ω j) ^ 2) ∂P := by
  have h1 : Integrable (fun ω => (prof ω 0 - prof ω (j + 1)) ^ 2) P := hDQ 0 (j + 1)
  have h2 : Integrable (fun ω => (prof ω 0 - prof ω j) ^ 2) P := hDQ 0 j
  have hsimp : ∀ ω, offered {0} (Finset.singleton_nonempty 0) (fun _ => 0) (prof ω) = prof ω 0 :=
    fun ω => offered_singleton_zero (prof ω)
  simp only [hsimp] at hz
  rw [hz, integral_const_mul, integral_sub h1 h2]

lemma factor_aesm_offered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {prof : Ω → Profile ℝ} (hprof : ∀ i, AEMeasurable (fun ω => prof ω i) P)
    (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) :
    AEStronglyMeasurable (fun ω => offered A hA f (prof ω) - prof ω 0) P := by
  have hoff := offered_ae_of_prof_ae hprof hA f
  have hsub := hoff.sub (hprof 0)
  exact hsub.aestronglyMeasurable

lemma factor_aesm_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {prof : Ω → Profile ℝ} (hprof : ∀ i, AEMeasurable (fun ω => prof ω i) P)
    (x y : ℤ) :
    AEStronglyMeasurable (fun ω => prof ω x - prof ω y) P := by
  have hsub := (hprof x).sub (hprof y)
  exact hsub.aestronglyMeasurable

/-- Half-square-difference integrand integrability. -/
lemma half_sq_diff_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B : Ω → ℝ}
    (hA : Integrable A P) (hB : Integrable B P) :
    Integrable (fun ω => (1 / 2 : ℝ) * (A ω - B ω)) P := by
  have h1 := hA.sub hB
  have h2 := h1.const_mul (1 / 2 : ℝ)
  exact h2

/-- Summed difference of the two table values telescopes to one product integral. -/
lemma gap_product_identity {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {prof : Ω → Profile ℝ}
    (hprof_ae : ∀ i, AEMeasurable (fun ω => prof ω i) P)
    {m : ℕ} (hSQ : ∀ (A : Finset ℤ) (hA : A.Nonempty), A ⊆ Finset.Icc (-(m : ℤ)) 0 →
      ∀ (f : ℤ → ℝ), A.sup' hA f = 0 → ∀ (c : ℤ),
        Integrable (fun ω => (offered A hA f (prof ω) - prof ω c) ^ 2) P)
    (hDQ : ∀ x y : ℤ, Integrable (fun ω => (prof ω x - prof ω y) ^ 2) P)
    {I : Finset ℤ} (hI : I.Nonempty) {f : ℤ → ℝ} {t : ℤ} {g₀ k : ℕ} (hgk : g₀ ≤ k)
    (hsubI : I ⊆ Finset.Icc (-(m : ℤ)) 0) (hfI : I.sup' hI f = 0)
    {It : Ordered.Table} {ρ Nreal : ℝ} {n : ℕ}
    (hl_eq : ∀ j ∈ Finset.Ico g₀ k,
      (It n Nreal ρ (FlatSide.experiment (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) ((j : ℤ) - t))).x =
      ∫ ω, (1 / 2 : ℝ) * ((offered I hI f (prof ω) - prof ω ((j : ℤ) + 1)) ^ 2 -
        (offered I hI f (prof ω) - prof ω (j : ℤ)) ^ 2) ∂P)
    (hr_eq : ∀ j ∈ Finset.Ico g₀ k,
      (It n Nreal ρ (FlatSide.experiment {0} (Finset.singleton_nonempty 0)
        (fun _ => 0) (j : ℤ))).x =
      ∫ ω, (1 / 2 : ℝ) * ((prof ω 0 - prof ω ((j : ℤ) + 1)) ^ 2 -
        (prof ω 0 - prof ω (j : ℤ)) ^ 2) ∂P) :
    (∑ j ∈ Finset.Ico g₀ k,
      ((It n Nreal ρ (FlatSide.experiment (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) ((j : ℤ) - t))).x -
        (It n Nreal ρ (FlatSide.experiment {0} (Finset.singleton_nonempty 0)
          (fun _ => 0) (j : ℤ))).x)) =
      ∫ ω, (offered I hI f (prof ω) - prof ω 0) *
        (prof ω (g₀ : ℤ) - prof ω (k : ℤ)) ∂P := by
  have huj : ∀ j : ℕ, Integrable (fun ω => (offered I hI f (prof ω) - prof ω 0) *
      (prof ω (j : ℤ) - prof ω ((j : ℤ) + 1))) P := by
    intro j
    exact integrable_mul_of_sq (factor_aesm_offered hprof_ae I hI f)
      (factor_aesm_diff hprof_ae (j : ℤ) ((j : ℤ) + 1))
      (hSQ I hI hsubI f hfI 0) (hDQ (j : ℤ) ((j : ℤ) + 1))
  have hdiff : ∀ j ∈ Finset.Ico g₀ k,
      ((It n Nreal ρ (FlatSide.experiment (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) ((j : ℤ) - t))).x -
        (It n Nreal ρ (FlatSide.experiment {0} (Finset.singleton_nonempty 0)
          (fun _ => 0) (j : ℤ))).x) =
        ∫ ω, (offered I hI f (prof ω) - prof ω 0) *
          (prof ω (j : ℤ) - prof ω ((j : ℤ) + 1)) ∂P := by
    intro j hj
    have hIl := half_sq_diff_int
      (hSQ I hI hsubI f hfI ((j : ℤ) + 1)) (hSQ I hI hsubI f hfI (j : ℤ))
    have hIr := half_sq_diff_int (hDQ 0 ((j : ℤ) + 1)) (hDQ 0 (j : ℤ))
    rw [hl_eq j hj, hr_eq j hj, ← integral_sub hIl hIr]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by ring
  rw [Finset.sum_congr rfl hdiff, ← integral_finsetSum _ (fun j _ => huj j)]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  dsimp only
  have hfac : ∀ j ∈ Finset.Ico g₀ k, (offered I hI f (prof ω) - prof ω 0) *
      (prof ω (j : ℤ) - prof ω ((j : ℤ) + 1)) =
      (offered I hI f (prof ω) - prof ω 0) *
        ((fun j : ℕ => prof ω (j : ℤ)) j - (fun j : ℕ => prof ω (j : ℤ)) (j + 1)) := by
    intro j hj
    simp only [Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
  have hs := sum_Ico_step (fun j : ℕ => prof ω (j : ℤ)) hgk
  have hs' : ∑ i ∈ Finset.Ico g₀ k, (prof ω (i : ℤ) - prof ω ((i : ℤ) + 1)) =
      prof ω (g₀ : ℤ) - prof ω (k : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hs
  exact congrArg (fun z => (offered I hI f (prof ω) - prof ω 0) * z) hs'

end FlatProof

end TetrominoDeposition.Gaussian
