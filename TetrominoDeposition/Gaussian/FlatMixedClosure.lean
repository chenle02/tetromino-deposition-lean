/-
Le Chen. Closure of G02: `flatMixedSupply : FlatMixedSupply`.
We subtract the comparison for a single starting point to cancel a common term. In this step we
follow the draft KPZ scaling for ballistic deposition directed by James Stephens, which relates it
to A conditional mean test for the directed landscape, a manuscript of the
FPP-fluctuations project.
-/
module

public import TetrominoDeposition.Gaussian.FlatMixedTarget
public import TetrominoDeposition.Gaussian.FlatMixed.Schedule
public import TetrominoDeposition.Gaussian.FlatMixed.PriceSum
public import TetrominoDeposition.Gaussian.FlatMixed.Exchange
public import TetrominoDeposition.Gaussian.FlatMixed.Experiment
public import TetrominoDeposition.Gaussian.FlatMixed.Algebra
public import TetrominoDeposition.Gaussian.FlatMixed.Moments
import TetrominoDeposition.Cell.ScoreFieldLaw
import TetrominoDeposition.Cell.SpatialOscillationClosure
import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

universe u

namespace TetrominoDeposition.Gaussian

open Graphical Cell Endgame

namespace FlatProof

def flatProf {Ω : Type*} (N : Ω → Counts) (M : Ω → Marks) (r : Time) (ω : Ω) : Profile ℝ :=
  fun i => scoreFromZero N M .output 0 i r ω

lemma flatProf_ae {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (hMC : MarkedClocks α P N B)
    (r : Time) (i : ℤ) : AEMeasurable (fun ω => flatProf N (marks ∘ B) r ω i) P := by
  exact lineScore_ae (B := marks ∘ B) (cell_inputs hMC) i (initialWindow r) .output 0

lemma rpow_neg_mul_self {m η : ℝ} (hm : 0 < m) :
    (m : ℝ) ^ (-η) * (m : ℝ) = (m : ℝ) ^ (1 - η) := by
  nth_rewrite 2 [← Real.rpow_one (m : ℝ)]
  rw [← Real.rpow_add hm]
  congr 1
  ring

lemma amgm_rhs_le {m C K η r_exp : ℝ} (hm : 0 < m) (hC : 0 < C) (hK : 0 < K)
    (hsum : η + r_exp = 1 - η) :
    ((m : ℝ) ^ (-η) * (C * m) + ((m : ℝ) ^ (-η))⁻¹ * (C * (K * m ^ r_exp))) / 2 ≤
      (C * (1 + K)) * (m : ℝ) ^ (1 - η) := by
  have h1 : (m : ℝ) ^ (-η) * (C * m) = C * (m : ℝ) ^ (1 - η) := by
    calc (m : ℝ) ^ (-η) * (C * m) = C * ((m : ℝ) ^ (-η) * (m : ℝ)) := by ring
      _ = C * (m : ℝ) ^ (1 - η) := by rw [rpow_neg_mul_self hm]
  have hrinv : ((m : ℝ) ^ (-η))⁻¹ = (m : ℝ) ^ η := by
    rw [Real.rpow_neg hm.le, inv_inv]
  have hpp : (m : ℝ) ^ η * (m : ℝ) ^ r_exp = (m : ℝ) ^ (η + r_exp) :=
    (Real.rpow_add hm η r_exp).symm
  have h2 : ((m : ℝ) ^ (-η))⁻¹ * (C * (K * m ^ r_exp)) = C * K * (m : ℝ) ^ (1 - η) := by
    rw [hrinv]
    calc (m : ℝ) ^ η * (C * (K * m ^ r_exp)) = (C * K) * ((m : ℝ) ^ η * (m : ℝ) ^ r_exp) := by ring
      _ = (C * K) * (m : ℝ) ^ (η + r_exp) := by rw [hpp]
      _ = (C * K) * (m : ℝ) ^ (1 - η) := by rw [hsum]
  rw [h1, h2]
  have hCK : (0 : ℝ) < C * K := mul_pos hC hK
  have hX : (0 : ℝ) ≤ (m : ℝ) ^ (1 - η) := Real.rpow_nonneg hm.le _
  have hexp1 : C * (1 + K) = C + C * K := by ring
  have hfac : (C + C * K) / 2 ≤ C * (1 + K) := by rw [hexp1]; linarith [hC, hCK]
  have heq : (C * (m : ℝ) ^ (1 - η) + C * K * (m : ℝ) ^ (1 - η)) / 2 =
      ((C + C * K) / 2) * (m : ℝ) ^ (1 - η) := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right hfac hX

lemma sum_Ico_abs_le {d : ℕ → ℝ} {B : ℝ} {g k m : ℕ}
    (hkm : k ≤ m) (hB : 0 ≤ B) (hD : ∀ j ∈ Finset.Ico g k, |d j| ≤ B) :
    |∑ j ∈ Finset.Ico g k, d j| ≤ (m : ℝ) * B := by
  have hcard : k - g ≤ m := by omega
  calc |∑ j ∈ Finset.Ico g k, d j| ≤ ∑ j ∈ Finset.Ico g k, |d j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.Ico g k, B := Finset.sum_le_sum hD
    _ = (((k - g : ℕ) : ℝ)) * B := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    _ ≤ (m : ℝ) * B := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact_mod_cast hcard

/-- The domain and `allowed` conditions for translated and reference experiments. -/
lemma allowed_pair {n_idx m k g₀ : ℕ} {g : ℝ} {W : ℕ → ℝ} {f : ℤ → ℝ}
    (hn1 : 1 ≤ n_idx) (h2mn : 2 * m ≤ n_idx) (hg : 0 < g) (hWm : (m : ℝ) ≤ W n_idx)
    {I : Finset ℤ} (hI : I.Nonempty) {t : ℤ}
    (hsubI : I ⊆ Finset.Icc (-(m : ℤ)) 0)
    (hsubAsh : I.image (fun i => i - t) ⊆ Finset.Icc (-(m : ℤ)) 0)
    (hmaxAsh : (I.image (fun i => i - t)).max' (hI.image _) = 0)
    (ht0 : t ≤ 0) (ht_lower : -(m : ℤ) ≤ t)
    (hg₀1 : 1 ≤ g₀) (hLn_g₀ : (n_idx : ℝ) ^ (-g) * W n_idx / 4 ≤ (g₀ : ℝ))
    (hkm : k ≤ m) {j : ℕ} (hj : j ∈ Finset.Ico g₀ k) :
    (I.image (fun i => i - t) ⊆ Finset.Icc (-(n_idx : ℤ)) 0) ∧
      (I ⊆ Finset.Icc (-(n_idx : ℤ)) 0) ∧
      (FlatSide.experiment (I.image (fun i => i - t)) (hI.image _)
        (fun a => f (a + t)) ((j : ℤ) - t)).allowed (n_idx : ℝ) (W n_idx) g ∧
      (FlatSide.experiment {0} (Finset.singleton_nonempty 0)
        (fun _ => 0) (j : ℤ)).allowed (n_idx : ℝ) (W n_idx) g := by
  obtain ⟨hgj, hjk⟩ := Finset.mem_Ico.mp hj
  have hjm : j ≤ m := le_trans (le_of_lt hjk) hkm
  have hmn : m ≤ n_idx := by omega
  have hmnZ : (m : ℤ) ≤ (n_idx : ℤ) := by exact_mod_cast hmn
  have hjmZ : (j : ℤ) ≤ (m : ℤ) := by exact_mod_cast hjm
  have h2mnZ : (2 : ℤ) * (m : ℤ) ≤ (n_idx : ℤ) := by exact_mod_cast h2mn
  have hn1R : (1 : ℝ) ≤ (n_idx : ℝ) := by exact_mod_cast hn1
  have hn_pow_ge1 : (1 : ℝ) ≤ (n_idx : ℝ) ^ g := Real.one_le_rpow hn1R hg.le
  have hW0 : (0 : ℝ) ≤ W n_idx := le_trans (Nat.cast_nonneg m) hWm
  have hW_le_powW : W n_idx ≤ (n_idx : ℝ) ^ g * W n_idx := by
    nth_rewrite 1 [← one_mul (W n_idx)]
    exact mul_le_mul_of_nonneg_right hn_pow_ge1 hW0
  have hsub_l_big : I.image (fun i => i - t) ⊆ Finset.Icc (-(n_idx : ℤ)) 0 := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp (hsubAsh ha)
    rw [Finset.mem_Icc]
    omega
  have hsubI_big : I ⊆ Finset.Icc (-(n_idx : ℤ)) 0 := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp (hsubI ha)
    rw [Finset.mem_Icc]
    omega
  have htR0 : (t : ℝ) ≤ 0 := by exact_mod_cast ht0
  have hlo_l : (n_idx : ℝ) ^ (-g) * W n_idx / 4 ≤ (((j : ℤ) - t : ℤ) : ℝ) := by
    have hgjR : (g₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgj
    have hcast1 : (((j : ℤ) - t : ℤ) : ℝ) = (j : ℝ) - (t : ℝ) := by push_cast; ring
    rw [hcast1]
    linarith only [hLn_g₀, hgjR, htR0]
  have hj'leR : (((j : ℤ) - t : ℤ) : ℝ) ≤ 2 * (m : ℝ) := by
    have hj'm : (j : ℤ) - t ≤ (2 : ℤ) * (m : ℤ) := by linarith only [hjmZ, ht_lower]
    exact_mod_cast hj'm
  have hup_l : (((j : ℤ) - t : ℤ) : ℝ) + (m : ℝ) ≤ 4 * (n_idx : ℝ) ^ g * W n_idx := by
    linarith only [hj'leR, hWm, hW_le_powW]
  have hj0_l : (0 : ℤ) < (j : ℤ) - t := by omega
  have hall_l := experiment_allowed_of_bounds (A := I.image (fun i => i - t))
    (f := fun a => f (a + t)) (n := (n_idx : ℝ)) (W := W n_idx) (g := g) (m := m)
    (hI.image _) hsubAsh hmaxAsh hj0_l hlo_l hup_l
  have hj0_r : (0 : ℤ) < (j : ℤ) := by
    have h1 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast le_trans hg₀1 hgj
    linarith
  have hcastj : (((j : ℤ)) : ℝ) = (j : ℝ) := by simp
  have hlo_r : (n_idx : ℝ) ^ (-g) * W n_idx / 4 ≤ (((j : ℤ)) : ℝ) := by
    rw [hcastj]
    have hgjR : (g₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgj
    linarith only [hLn_g₀, hgjR]
  have hup_r : (((j : ℤ)) : ℝ) ≤ 4 * (n_idx : ℝ) ^ g * W n_idx := by
    have hjR : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
    rw [hcastj]
    linarith only [hjR, hWm, hW_le_powW]
  have hall_r := reference_allowed_of_bounds (n := (n_idx : ℝ)) (W := W n_idx) (g := g)
    (j := (j : ℤ)) hj0_r hlo_r hup_r
  exact ⟨hsub_l_big, hsubI_big, hall_l, hall_r⟩


/-- AM-GM bound for the product at one site `x` inside `[-g₀, g₀]`. -/
lemma amgm_cut_bound {K : ℕ → ℝ} {Cosc Kg η r_exp : ℝ} {Ω : Type u}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {prof : Ω → Profile ℝ} {m g₀ : ℕ}
    (hosq : OscSq.{u} K Cosc) (hCosc : 0 < Cosc)
    (hsp : SpatialMoments P prof K) (hmeas : ∀ i : ℤ, AEMeasurable (fun ω => prof ω i) P)
    {I : Finset ℤ} (hI : I.Nonempty) {f : ℤ → ℝ}
    (hsubI : I ⊆ Finset.Icc (-(m : ℤ)) 0) (hfI : I.sup' hI f = 0) (hm1 : 1 ≤ m)
    (hg₀1 : 1 ≤ g₀) (_hr_exp : 0 < r_exp) (_hη : 0 < η) (hηsum : η + r_exp = 1 - η)
    (hKg : 0 < Kg) (hG₀ : (g₀ : ℝ) ≤ Kg * (m : ℝ) ^ r_exp)
    {x : ℤ} (hx1 : -(g₀ : ℤ) ≤ x) (hx2 : x ≤ (g₀ : ℤ)) :
    |∫ ω, (offered I hI f (prof ω) - prof ω 0) * (prof ω x - prof ω 0) ∂P| ≤
      (Cosc * (1 + Kg)) * (m : ℝ) ^ (1 - η) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hl := offered_sq_bound hosq P hsp hmeas hI f hm1 hsubI hfI
  have hb := diff_sq_bound hosq P hsp hmeas hg₀1 (x := x) (y := 0) (by omega) (by omega)
  have hb_sq_int : Integrable (fun ω => (prof ω x - prof ω 0) ^ 2) P := hb.1
  have ha_sq_int : Integrable (fun ω => (offered I hI f (prof ω) - prof ω 0) ^ 2) P := hl.1
  have ha_aesm : AEStronglyMeasurable (fun ω => offered I hI f (prof ω) - prof ω 0) P :=
    factor_aesm_offered hmeas I hI f
  have hb_aesm : AEStronglyMeasurable (fun ω => prof ω x - prof ω 0) P :=
    factor_aesm_diff hmeas x 0
  have hb_B : (∫ ω, (prof ω x - prof ω 0) ^ 2 ∂P) ≤ Cosc * (Kg * (m : ℝ) ^ r_exp) := by
    have hmul := mul_le_mul_of_nonneg_left hG₀ hCosc.le
    exact hb.2.trans hmul
  have hrpos : (0 : ℝ) < (m : ℝ) ^ (-η) := Real.rpow_pos_of_pos hm0 _
  have ham := integral_mul_bound' ha_aesm hb_aesm ha_sq_int hb_sq_int hl.2 hb_B hrpos
  exact ham.trans (amgm_rhs_le hm0 hCosc hKg hηsum)

/-- Gap product bound for `g₀ ≤ k` from the summed price comparison and AM-GM. -/
lemma gap_abs_le {K : ℕ → ℝ} {Cosc Kg η r_exp : ℝ} {Ω : Type u}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {prof : Ω → Profile ℝ} {m g₀ k : ℕ}
    (hosq : OscSq.{u} K Cosc) (hCosc : 0 < Cosc)
    (hsp : SpatialMoments P prof K) (hprof_ae : ∀ i, AEMeasurable (fun ω => prof ω i) P)
    (hSQ : ∀ (A : Finset ℤ) (hA : A.Nonempty), A ⊆ Finset.Icc (-(m : ℤ)) 0 →
      ∀ (f : ℤ → ℝ), A.sup' hA f = 0 → ∀ (c : ℤ),
        Integrable (fun ω => (offered A hA f (prof ω) - prof ω c) ^ 2) P)
    (hDQ : ∀ x y : ℤ, Integrable (fun ω => (prof ω x - prof ω y) ^ 2) P)
    {I : Finset ℤ} (hI : I.Nonempty) {f : ℤ → ℝ} {t : ℤ}
    (hgk : g₀ ≤ k) (hg₀1 : 1 ≤ g₀) (hk_le_m : k ≤ m)
    (hsubI : I ⊆ Finset.Icc (-(m : ℤ)) 0) (hfI : I.sup' hI f = 0) (hm1 : 1 ≤ m)
    (hr_exp : 0 < r_exp) (hη : 0 < η) (hηsum : η + r_exp = 1 - η)
    (hKg : 0 < Kg) (hG₀ : (g₀ : ℝ) ≤ Kg * (m : ℝ) ^ r_exp)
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
      (m : ℝ) * Bsum + (Cosc * (1 + Kg)) * (m : ℝ) ^ (1 - η) := by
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
  have hB_bound := amgm_cut_bound P hosq hCosc hsp hprof_ae hI hsubI hfI hm1 hg₀1
    hr_exp hη hηsum hKg hG₀ (x := (g₀ : ℤ)) (hx1 := by omega) (hx2 := by omega)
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
    _ ≤ (m : ℝ) * Bsum + (Cosc * (1 + Kg)) * (m : ℝ) ^ (1 - η) :=
        add_le_add hA_bound hB_bound


lemma pow_exponents_le {m α₁ η β A₁ A₂ : ℝ} (hm : (1 : ℝ) ≤ m)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hβ₁ : β ≤ α₁) (hβ₂ : β ≤ η) :
    A₁ * (m : ℝ) ^ (1 - α₁) + A₂ * (m : ℝ) ^ (1 - η) ≤ (A₁ + A₂) * (m : ℝ) ^ (1 - β) := by
  have h1 : (m : ℝ) ^ (1 - α₁) ≤ (m : ℝ) ^ (1 - β) :=
    Real.rpow_le_rpow_of_exponent_le hm (by linarith only [hβ₁])
  have h2 : (m : ℝ) ^ (1 - η) ≤ (m : ℝ) ^ (1 - β) :=
    Real.rpow_le_rpow_of_exponent_le hm (by linarith only [hβ₂])
  have m1 := mul_le_mul_of_nonneg_left h1 hA₁
  have m2 := mul_le_mul_of_nonneg_left h2 hA₂
  calc A₁ * (m : ℝ) ^ (1 - α₁) + A₂ * (m : ℝ) ^ (1 - η)
      ≤ A₁ * (m : ℝ) ^ (1 - β) + A₂ * (m : ℝ) ^ (1 - β) := add_le_add m1 m2
    _ = (A₁ + A₂) * (m : ℝ) ^ (1 - β) := by ring

lemma pow_single_le {m α₁ η β A₁ A₂ : ℝ} (hm : (1 : ℝ) ≤ m)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (_hβ₁ : β ≤ α₁) (hβ₂ : β ≤ η) :
    A₂ * (m : ℝ) ^ (1 - η) ≤ (A₁ + A₂) * (m : ℝ) ^ (1 - β) := by
  have h2 : (m : ℝ) ^ (1 - η) ≤ (m : ℝ) ^ (1 - β) :=
    Real.rpow_le_rpow_of_exponent_le hm (by linarith only [hβ₂])
  have m2 := mul_le_mul_of_nonneg_left h2 hA₂
  have hc : A₂ ≤ A₁ + A₂ := by linarith only [hA₁]
  have hm3 : A₂ * (m : ℝ) ^ (1 - β) ≤ (A₁ + A₂) * (m : ℝ) ^ (1 - β) :=
    mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (le_trans (by norm_num) hm) _)
  exact m2.trans hm3

/-- G02: the flat mixed supply. -/
theorem flatMixedSupply : FlatMixedSupply.{u} := by
  intro α hα S v hS hM It ρ ζ g hρ hζ hg
  dsimp only
  intro hP hF hU
  obtain ⟨K, hK⟩ := hM
  obtain ⟨Cosc, hCosc, hosc⟩ := spatialOscillation.{u}.1 K 2 (by norm_num)
  have hrpow2 (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by norm_num
  have hosq : OscSq.{u} K Cosc := by
    constructor
    · intro Ω _ P _ prof hsp n y hn
      have hm := (hosc Ω P prof hsp n hn y).2.1
      simpa only [hrpow2, sq_abs] using hm
    · intro Ω _ P _ prof hsp n y hn
      have hm := (hosc Ω P prof hsp n hn y).2.2
      simpa only [hrpow2, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)] using hm
  obtain ⟨n, ε, cB, C_W, hε, hcB, hCW, hNtend, hB_ev, hW_ev⟩ := crossing_choice hS hζ
  obtain ⟨cdiff, Cdiff, hcdiff, hCdiff, hxev⟩ := x_diff_bound hF hU
  have hn_nat_tend : Tendsto n atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [hW_ev, eventually_ge_atTop b] with m hm hb
    have h2mn : 2 * m ≤ n m := by exact_mod_cast hm.2.2.1
    omega
  set K0 : ℝ := C_W / 4 with hK0def
  set Kg : ℝ := K0 + 2 with hKgdef
  have hK0pos : 0 < K0 := by rw [hK0def]; positivity
  have hKgpos : 0 < Kg := by rw [hKgdef]; positivity
  set r_exp : ℝ := max (1 - g) (1 / 2) with hrexpdef
  have hrexp_pos : 0 < r_exp := by
    rw [hrexpdef]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
  have hrexp_lt1 : r_exp < 1 := by
    rw [hrexpdef, max_lt_iff]
    constructor <;> linarith
  set η : ℝ := (1 - r_exp) / 2 with hηdef
  have hηpos : 0 < η := by rw [hηdef]; linarith
  have hηsum : η + r_exp = 1 - η := by rw [hηdef]; ring
  set β : ℝ := min cdiff η with hβdef
  have hβpos : 0 < β := lt_min hcdiff hηpos
  have hβ_cd : β ≤ cdiff := by rw [hβdef]; exact min_le_left _ _
  have hβ_η : β ≤ η := by rw [hβdef]; exact min_le_right _ _
  set Cfin : ℝ := Cdiff + Cosc * (1 + Kg) with hCfindef
  have hCfinpos : 0 < Cfin := by rw [hCfindef]; positivity
  have hage_ev : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ ((horizonOf ζ (n m) : Time) : ℝ) := by
    filter_upwards [hNtend.eventually_ge_atTop (1 : ℝ)] with m hm
    exact hm
  refine ⟨β, ε, hβpos, hε, ?_⟩
  unfold FlatMixed
  refine ⟨fun m => horizonOf ζ (n m), hNtend, cB, Cfin, hcB, hCfinpos, ?_⟩
  filter_upwards [hB_ev, hW_ev, hage_ev, hn_nat_tend.eventually hP,
    hn_nat_tend.eventually hxev, eventually_ge_atTop (1 : ℕ)] with m hmB hmW hage hpr hx hm1
  dsimp only at hpr hx
  refine ⟨hmB, ?_⟩
  intro Ω _ X hXα
  dsimp only
  intro k hk1 hkm I_list hI_list hsubI_list f hfnorm
  have hMC : MarkedClocks α X.law X.N X.B := hXα ▸ X.clocks
  set r : Time := horizonOf ζ (n m) with hrdef
  set prof : Ω → Profile ℝ := flatProf X.N (marks ∘ X.B) r with hprofdef
  have hprof_ae : ∀ i : ℤ, AEMeasurable (fun ω => prof ω i) X.law :=
    fun i => flatProf_ae hMC r i
  have hsp : SpatialMoments X.law prof K := by
    have h := hK Ω X.law X.N X.B hMC r hage
    exact h
  have hDQ : ∀ x y : ℤ, Integrable (fun ω => (prof ω x - prof ω y) ^ 2) X.law :=
    all_diff_sq_int hosq X.law hsp hprof_ae
  set t : ℤ := I_list.max' hI_list with htdef
  obtain ⟨hsubAsh0, hmaxAsh0⟩ := shifted_list_subset_and_max hI_list hsubI_list
  have hsubAsh' : I_list.image (fun i => i - t) ⊆ Finset.Icc (-(m : ℤ)) 0 := by exact hsubAsh0
  have hmaxAsh' : (I_list.image (fun i => i - t)).max' (hI_list.image _) = 0 := by exact hmaxAsh0
  have ht0 : t ≤ 0 := by
    apply Finset.max'_le
    intro b hb
    exact (Finset.mem_Icc.mp (hsubI_list hb)).2
  have ht_lower : -(m : ℤ) ≤ t := by
    have htmem : t ∈ I_list := I_list.max'_mem hI_list
    exact (Finset.mem_Icc.mp (hsubI_list htmem)).1
  have hf_sh : (I_list.image (fun i => i - t)).sup' (hI_list.image _) (fun a => f (a + t)) = 0 :=
    offered_sup'_shift_zero I_list hI_list f t hfnorm
  have hSQ : ∀ (A : Finset ℤ) (hA : A.Nonempty), A ⊆ Finset.Icc (-(m : ℤ)) 0 →
      ∀ (f : ℤ → ℝ), A.sup' hA f = 0 → ∀ (c : ℤ),
        Integrable (fun ω => (offered A hA f (prof ω) - prof ω c) ^ 2) X.law := by
    intro A hA hsub f hf
    exact all_offered_cut_sq_int hosq X.law hsp hprof_ae hA f hm1 hsub hf
  have hWm : (m : ℝ) ≤ (fun n : ℕ => S.W n) (n m) := by exact hmW.1
  have hn1 : 1 ≤ n m := by
    have h2mn : 2 * m ≤ n m := by exact_mod_cast hmW.2.2.1
    omega
  have h2mn : 2 * m ≤ n m := by exact_mod_cast hmW.2.2.1
  set Ln : ℝ := (n m : ℝ) ^ (-g) * S.W (n m) / 4 with hLndef
  have hWm0 : (0 : ℝ) ≤ S.W (n m) := le_trans (Nat.cast_nonneg m) (by exact hmW.1)
  have hLn0 : (0 : ℝ) ≤ Ln := by rw [hLndef]; positivity
  set g₀ : ℕ := max 1 ⌈Ln⌉₊ with hg₀def
  have hg₀1 : 1 ≤ g₀ := le_max_left _ _
  have hLn_le_g₀ : Ln ≤ (g₀ : ℝ) := by
    have hceil : Ln ≤ (⌈Ln⌉₊ : ℝ) := Nat.le_ceil _
    have hmax : (⌈Ln⌉₊ : ℝ) ≤ (g₀ : ℝ) := by
      rw [hg₀def]
      exact_mod_cast le_max_right 1 ⌈Ln⌉₊
    linarith only [hceil, hmax]
  have hL_le_K0 : Ln ≤ K0 * (m : ℝ) ^ (1 - g) := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hmnR : (m : ℝ) ≤ (n m : ℝ) := by
      have h2R : 2 * (m : ℝ) ≤ (n m : ℝ) := by exact hmW.2.2.1
      linarith only [h2R, hm0]
    have hn_neg : (n m : ℝ) ^ (-g) ≤ (m : ℝ) ^ (-g) :=
      Real.rpow_le_rpow_of_nonpos hm0 hmnR (by linarith)
    have hWle : S.W (n m) ≤ C_W * (m : ℝ) := hmW.2.1
    have hnum_le : (n m : ℝ) ^ (-g) * S.W (n m) ≤ (m : ℝ) ^ (-g) * (C_W * m) :=
      mul_le_mul hn_neg hWle hWm0 (Real.rpow_nonneg hm0.le _)
    have hdiv_le : Ln ≤ ((m : ℝ) ^ (-g) * (C_W * m)) / 4 := by
      rw [hLndef, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hnum_le (by norm_num)
    have heq : ((m : ℝ) ^ (-g) * (C_W * m)) / 4 = K0 * (m : ℝ) ^ (1 - g) := by
      have hpm : (m : ℝ) ^ (-g) * (m : ℝ) = (m : ℝ) ^ (1 - g) := rpow_neg_mul_self hm0
      rw [hK0def]
      calc ((m : ℝ) ^ (-g) * (C_W * m)) / 4 = (C_W / 4) * ((m : ℝ) ^ (-g) * (m : ℝ)) := by ring
        _ = (C_W / 4) * (m : ℝ) ^ (1 - g) := by rw [hpm]
    exact hdiv_le.trans_eq heq
  have hG₀_upper : (g₀ : ℝ) ≤ Kg * (m : ℝ) ^ r_exp := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hceil_up : (⌈Ln⌉₊ : ℝ) < Ln + 1 := Nat.ceil_lt_add_one hLn0
    have hg₀_le : (g₀ : ℝ) ≤ 1 + (⌈Ln⌉₊ : ℝ) := by
      have hm_le : max 1 ⌈Ln⌉₊ ≤ 1 + ⌈Ln⌉₊ := by omega
      rw [hg₀def]
      exact_mod_cast hm_le
    have hrpow_le : (m : ℝ) ^ (1 - g) ≤ (m : ℝ) ^ r_exp :=
      Real.rpow_le_rpow_of_exponent_le hmR (le_max_left _ _)
    have hKmul := mul_le_mul_of_nonneg_left hrpow_le hK0pos.le
    have hone_le : (1 : ℝ) ≤ (m : ℝ) ^ r_exp := Real.one_le_rpow hmR hrexp_pos.le
    have hexpKg : Kg * (m : ℝ) ^ r_exp = K0 * (m : ℝ) ^ r_exp + 2 * (m : ℝ) ^ r_exp := by
      rw [hKgdef]; ring
    rw [hexpKg]
    have h1 : (g₀ : ℝ) ≤ K0 * (m : ℝ) ^ (1 - g) + 2 := by
      linarith only [hg₀_le, hceil_up, hL_le_K0]
    linarith only [h1, hKmul, hone_le]
  have hpx := hpr Ω X hXα
  dsimp only at hpx
  have hIdent : IdentDistrib (fun ω a => prof ω (a + t)) (fun ω a => prof ω a) X.law X.law := by
    exact profile_shift_ident hMC r t
  have hl_eq : ∀ j ∈ Finset.Ico g₀ k,
      (It (n m) ((n m : ℝ) ^ (1 + ζ)) ρ (FlatSide.experiment
        (I_list.image (fun i => i - t)) (hI_list.image _)
        (fun a => f (a + t)) ((j : ℤ) - t))).x =
      ∫ ω, (1 / 2 : ℝ) * ((offered I_list hI_list f (prof ω) - prof ω ((j : ℤ) + 1)) ^ 2 -
        (offered I_list hI_list f (prof ω) - prof ω (j : ℤ)) ^ 2) ∂X.law := by
    intro j hj
    have hsub_l_big : I_list.image (fun i => i - t) ⊆ Finset.Icc (-(n m : ℤ)) 0 := by
      have hmn : m ≤ n m := by omega
      intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp (hsubAsh' ha)
      rw [Finset.mem_Icc]
      omega
    have hgj := (Finset.mem_Ico.mp hj).1
    have hjmZ : (j : ℤ) ≤ (m : ℤ) := by exact_mod_cast le_trans (le_of_lt (Finset.mem_Ico.mp hj).2) hkm
    have hj'm : (j : ℤ) - t ≤ (2 : ℤ) * (m : ℤ) := by linarith only [hjmZ, ht_lower]
    have h2mnZ : (2 : ℤ) * (m : ℤ) ≤ (n m : ℤ) := by exact_mod_cast h2mn
    have hj'0 : (0 : ℤ) < (j : ℤ) - t := by
      have h1 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast le_trans hg₀1 hgj
      linarith only [h1, ht0]
    have hj'le : (j : ℤ) - t ≤ (n m : ℤ) := by linarith only [hj'm, h2mnZ]
    have ha_l := (allowed_pair (W := fun n : ℕ => S.W n) (f := f) hn1 h2mn hg hWm hI_list hsubI_list
      hsubAsh' hmaxAsh' ht0 ht_lower hg₀1 (by rw [← hLndef]; exact hLn_le_g₀) hkm hj)
    have hall_l := ha_l.2.2.1
    have hzraw := hpx _ _ _ _ hsub_l_big hmaxAsh' hj'0 hj'le hall_l
    exact left_price_translated X.law hprof_ae hSQ hI_list hsubAsh' hf_sh hsubI_list hfnorm
      (j := (j : ℤ)) (j' := (j : ℤ) - t) (t := t) (hj' := rfl) hzraw (Nreal := (n m : ℝ) ^ (1 + ζ))
      (n := n m) hIdent
  have hr_eq : ∀ j ∈ Finset.Ico g₀ k,
      (It (n m) ((n m : ℝ) ^ (1 + ζ)) ρ (FlatSide.experiment {0} (Finset.singleton_nonempty 0)
        (fun _ => 0) (j : ℤ))).x =
      ∫ ω, (1 / 2 : ℝ) * ((prof ω 0 - prof ω ((j : ℤ) + 1)) ^ 2 -
        (prof ω 0 - prof ω (j : ℤ)) ^ 2) ∂X.law := by
    intro j hj
    have hall_r := (allowed_pair (W := fun n : ℕ => S.W n) (f := f) hn1 h2mn hg hWm hI_list hsubI_list
      hsubAsh' hmaxAsh' ht0 ht_lower hg₀1 (by rw [← hLndef]; exact hLn_le_g₀) hkm hj).2.2.2
    have hsubO : ({0} : Finset ℤ) ⊆ Finset.Icc (-(n m : ℤ)) 0 := by
      have hmn : m ≤ n m := by omega
      rw [Finset.singleton_subset_iff, Finset.mem_Icc]
      omega
    have hmaxO : ({0} : Finset ℤ).max' (Finset.singleton_nonempty 0) = 0 := by simp
    have hj0r : (0 : ℤ) < (j : ℤ) := by
      have h1 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast le_trans hg₀1 (Finset.mem_Ico.mp hj).1
      linarith
    have hjn : (j : ℤ) ≤ (n m : ℤ) := by
      have hjmZ : (j : ℤ) ≤ (m : ℤ) := by exact_mod_cast le_trans (le_of_lt (Finset.mem_Ico.mp hj).2) hkm
      have hmnZ : (m : ℤ) ≤ (n m : ℤ) := by exact_mod_cast (show m ≤ n m by omega)
      linarith
    have hzraw := hpx {0} (Finset.singleton_nonempty 0) (fun _ => 0) (j : ℤ)
      hsubO hmaxO hj0r hjn hall_r
    exact reference_price_integral X.law hDQ (j := (j : ℤ)) (Nreal := (n m : ℝ) ^ (1 + ζ)) hzraw
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  by_cases hgk : g₀ ≤ k
  · have hgap := gap_abs_le X.law hosq hCosc hsp hprof_ae hSQ hDQ hI_list hgk hg₀1 hkm
      hsubI_list hfnorm hm1 hrexp_pos hηpos hηsum hKgpos hG₀_upper
      (Bsum := Cdiff * (n m : ℝ) ^ (-cdiff)) (It := It) (ρ := ρ) (n := n m)
      (by positivity) (fun j hj => hx _ _ (allowed_pair (W := fun n : ℕ => S.W n) (f := f)
        hn1 h2mn hg hWm hI_list hsubI_list hsubAsh' hmaxAsh' ht0 ht_lower hg₀1
        (by rw [← hLndef]; exact hLn_le_g₀) hkm hj).2.2.1
        (allowed_pair (W := fun n : ℕ => S.W n) (f := f) hn1 h2mn hg hWm hI_list hsubI_list
        hsubAsh' hmaxAsh' ht0 ht_lower hg₀1 (by rw [← hLndef]; exact hLn_le_g₀) hkm hj).2.2.2)
      hl_eq hr_eq
    have hm0 : (0 : ℝ) < m := by linarith
    have hmnR : (m : ℝ) ≤ (n m : ℝ) := by
      have h2R : 2 * (m : ℝ) ≤ (n m : ℝ) := hmW.2.2.1
      linarith
    have hncd : (n m : ℝ) ^ (-cdiff) ≤ (m : ℝ) ^ (-cdiff) :=
      Real.rpow_le_rpow_of_nonpos hm0 hmnR (by linarith)
    have hmulcd := mul_le_mul_of_nonneg_left hncd hCdiff.le
    have hsumcd := mul_le_mul_of_nonneg_left hmulcd (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have heqcd : (m : ℝ) * (Cdiff * (m : ℝ) ^ (-cdiff)) = Cdiff * (m : ℝ) ^ (1 - cdiff) := by
      have hpm : (m : ℝ) ^ (-cdiff) * (m : ℝ) = (m : ℝ) ^ (1 - cdiff) := rpow_neg_mul_self hm0
      calc (m : ℝ) * (Cdiff * (m : ℝ) ^ (-cdiff)) = Cdiff * ((m : ℝ) ^ (-cdiff) * (m : ℝ)) := by ring
        _ = Cdiff * (m : ℝ) ^ (1 - cdiff) := by rw [hpm]
    have hstep1 : (m : ℝ) * (Cdiff * (n m : ℝ) ^ (-cdiff)) +
        (Cosc * (1 + Kg)) * (m : ℝ) ^ (1 - η) ≤
        Cdiff * (m : ℝ) ^ (1 - cdiff) + (Cosc * (1 + Kg)) * (m : ℝ) ^ (1 - η) := by
      rw [heqcd] at hsumcd
      exact add_le_add hsumcd le_rfl
    have hfin := hstep1.trans (pow_exponents_le hmR hCdiff.le (by positivity : (0 : ℝ) ≤ Cosc * (1 + Kg))
      hβ_cd hβ_η)
    exact hgap.trans hfin
  · have hk_le_g₀ : k ≤ g₀ := le_of_lt (lt_of_not_ge hgk)
    have hk_le_g₀Z : (k : ℤ) ≤ (g₀ : ℤ) := by exact_mod_cast hk_le_g₀
    have hk1Z : -(g₀ : ℤ) ≤ (k : ℤ) := by
      have hk1Z' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
      have hg₀Z : (1 : ℤ) ≤ (g₀ : ℤ) := by exact_mod_cast hg₀1
      omega
    have hsmall := amgm_cut_bound X.law hosq hCosc hsp hprof_ae hI_list hsubI_list hfnorm hm1 hg₀1
      hrexp_pos hηpos hηsum hKgpos hG₀_upper (x := (k : ℤ)) (hx1 := hk1Z) (hx2 := hk_le_g₀Z)
    have hsingle := pow_single_le hmR hCdiff.le (by positivity : (0 : ℝ) ≤ Cosc * (1 + Kg))
      hβ_cd hβ_η
    exact hsmall.trans hsingle

end FlatProof

/-- G02 flat mixed supply. -/
theorem flatMixedSupply : FlatMixedSupply.{u} := FlatProof.flatMixedSupply

end TetrominoDeposition.Gaussian
