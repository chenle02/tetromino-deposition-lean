/- Le Chen. Square M1, P:sh-mixed. Book, Chapter 20. -/
module

public import TetrominoDeposition.Gaussian.FlatMixedClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.FlatComparison
open Graphical Gaussian
universe u

open Cell Gaussian.FlatProof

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

/-- Adapt Gaussian.FlatProof.gap_abs_le to keep the exact rounded gap
and the square-root error. The telescoping identity itself is unchanged. -/
lemma gap_bound {K : ℕ → ℝ} {Cosc : ℝ} {Ω : Type u}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {prof : Ω → Profile ℝ} {m g₀ k : ℕ}
    (hosq : OscSq.{u} K Cosc)
    (hsp : SpatialMoments P prof K) (hprof_ae : ∀ i, AEMeasurable (fun ω => prof ω i) P)
    (hSQ : ∀ (A : Finset ℤ) (hA : A.Nonempty), A ⊆ Finset.Icc (-(m : ℤ)) 0 →
      ∀ (f : ℤ → ℝ), A.sup' hA f = 0 → ∀ (c : ℤ),
        Integrable (fun ω => (offered A hA f (prof ω) - prof ω c) ^ 2) P)
    (hDQ : ∀ x y : ℤ, Integrable (fun ω => (prof ω x - prof ω y) ^ 2) P)
    {I : Finset ℤ} (hI : I.Nonempty) {f : ℤ → ℝ} {t : ℤ}
    (hgk : g₀ ≤ k) (hk_le_m : k ≤ m)
    (hsubI : I ⊆ Finset.Icc (-(m : ℤ)) 0) (hfI : I.sup' hI f = 0) (hm1 : 1 ≤ m)
    {d : ℕ} (hd : 1 ≤ d) (hgd : g₀ ≤ d)
    {It : Ordered.Table} {ρ Nreal Bsum : ℝ} {n : ℕ}
    (hBsum : 0 ≤ Bsum)
    (hDiff : ∀ j ∈ Finset.Ico g₀ k,
      |(It n Nreal ρ (FlatSide.experiment (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) ((j : ℤ) - t))).x -
        (It n Nreal ρ (FlatSide.experiment {0} (Finset.singleton_nonempty 0)
          (fun _ => 0) (j : ℤ))).x| ≤ Bsum)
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
    |∫ ω, (offered I hI f (prof ω) - prof ω 0) * (prof ω (k : ℤ) - prof ω 0) ∂P| ≤
      (m : ℝ) * Bsum + Cosc * m * √((d : ℝ) / m) := by
  have htel := gap_product_identity P hprof_ae hSQ hDQ hI hgk hsubI hfI hl_eq hr_eq
  have hsum_bound : |∑ j ∈ Finset.Ico g₀ k,
      ((It n Nreal ρ (FlatSide.experiment (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) ((j : ℤ) - t))).x -
        (It n Nreal ρ (FlatSide.experiment {0} (Finset.singleton_nonempty 0)
          (fun _ => 0) (j : ℤ))).x)| ≤ (m : ℝ) * Bsum :=
    sum_Ico_abs_le hk_le_m hBsum hDiff
  have hA_bound : |∫ ω, (offered I hI f (prof ω) - prof ω 0) *
      (prof ω (k : ℤ) - prof ω (g₀ : ℤ)) ∂P| ≤ (m : ℝ) * Bsum := by
    have heq : (∫ ω, (offered I hI f (prof ω) - prof ω 0) *
        (prof ω (k : ℤ) - prof ω (g₀ : ℤ)) ∂P) =
        -(∫ ω, (offered I hI f (prof ω) - prof ω 0) *
          (prof ω (g₀ : ℤ) - prof ω (k : ℤ)) ∂P) := by
      calc (∫ ω, (offered I hI f (prof ω) - prof ω 0) *
            (prof ω (k : ℤ) - prof ω (g₀ : ℤ)) ∂P)
          = ∫ ω, -((offered I hI f (prof ω) - prof ω 0) *
            (prof ω (g₀ : ℤ) - prof ω (k : ℤ))) ∂P :=
            integral_congr_ae (Eventually.of_forall fun ω => by ring)
        _ = _ := integral_neg _
    rw [heq, abs_neg, ← htel]
    exact hsum_bound
  have hB_bound := initial P hosq hsp hprof_ae hI hsubI hfI hm1 hd hgd
  have hA_int : Integrable (fun ω => (offered I hI f (prof ω) - prof ω 0) *
      (prof ω (k : ℤ) - prof ω (g₀ : ℤ))) P :=
    integrable_mul_of_sq (factor_aesm_offered hprof_ae I hI f)
      (factor_aesm_diff hprof_ae (k : ℤ) (g₀ : ℤ))
      (hSQ I hI hsubI f hfI 0) (hDQ (k : ℤ) (g₀ : ℤ))
  have hB_int : Integrable (fun ω => (offered I hI f (prof ω) - prof ω 0) *
      (prof ω (g₀ : ℤ) - prof ω 0)) P :=
    integrable_mul_of_sq (factor_aesm_offered hprof_ae I hI f)
      (factor_aesm_diff hprof_ae (g₀ : ℤ) 0)
      (hSQ I hI hsubI f hfI 0) (hDQ (g₀ : ℤ) 0)
  have hsplit : (∫ ω, (offered I hI f (prof ω) - prof ω 0) *
        (prof ω (k : ℤ) - prof ω 0) ∂P) =
      (∫ ω, (offered I hI f (prof ω) - prof ω 0) *
        (prof ω (k : ℤ) - prof ω (g₀ : ℤ)) ∂P) +
      (∫ ω, (offered I hI f (prof ω) - prof ω 0) *
        (prof ω (g₀ : ℤ) - prof ω 0) ∂P) := by
    calc (∫ ω, (offered I hI f (prof ω) - prof ω 0) *
          (prof ω (k : ℤ) - prof ω 0) ∂P)
        = ∫ ω, ((offered I hI f (prof ω) - prof ω 0) *
            (prof ω (k : ℤ) - prof ω (g₀ : ℤ)) +
          (offered I hI f (prof ω) - prof ω 0) *
            (prof ω (g₀ : ℤ) - prof ω 0)) ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω => by ring)
      _ = _ := integral_add hA_int hB_int
  calc |∫ ω, (offered I hI f (prof ω) - prof ω 0) * (prof ω (k : ℤ) - prof ω 0) ∂P|
      ≤ |∫ ω, (offered I hI f (prof ω) - prof ω 0) *
          (prof ω (k : ℤ) - prof ω (g₀ : ℤ)) ∂P| +
        |∫ ω, (offered I hI f (prof ω) - prof ω 0) *
          (prof ω (g₀ : ℤ) - prof ω 0) ∂P| := by rw [hsplit]; exact abs_add_le _ _
    _ ≤ (m : ℝ) * Bsum + Cosc * m * √((d : ℝ) / m) :=
        add_le_add hA_bound hB_bound

end TetrominoDeposition.Sh.FlatComparison
