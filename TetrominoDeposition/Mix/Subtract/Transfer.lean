/-
Le Chen. Unit G1 of plan (c): from the flat profile to a stationary law, with explicit
constants. The coupling is cut off at the size of the profiles, as in the unit G02 for one
fraction.
-/
module

public import TetrominoDeposition.Mix.Subtract.Flat
public import TetrominoDeposition.Gaussian.CommonTarget

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory

namespace TetrominoDeposition.Mix.Subtract

open Gaussian (offered Law MixedBound)
open Gaussian.Transfer
open Graphical (Profile)

/-- Two profiles whose bonds differ by at most J/b in mean, where b ≥ √m m^ε / 2, have mixed moments
that differ by a power less than m. The constant is written out. -/
lemma transfer_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y F : Ω → Profile ℝ} {m : ℕ} {K L C b J β ε δ : ℝ} (hm : 1 ≤ m) (hJ : 0 < J) (hK : 0 < K)
    (hL : 0 < L) (hC : 0 < C) (hd : 0 < δ) (hβ : δ ≤ β) (hε : δ ≤ ε/3)
    (hb : 1/2 * Real.sqrt m * (m:ℝ) ^ ε ≤ b) (hY : Fourth P Y m K) (hF : Fourth P F m L)
    (hj : ∀ i, Integrable (fun ω => jump (Y ω) (F ω) i) P ∧
      (∫ ω, jump (Y ω) (F ω) i ∂P) ≤ J / b) (a : Test m)
    (hflat : |∫ ω, a.prod (F ω) ∂P| ≤ C * (m:ℝ) ^ (1-β)) :
    |∫ ω, a.prod (Y ω) ∂P| ≤ (2*J/(1/2) + 4*(K+L) + C) * (m:ℝ) ^ (1-δ) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 := zero_lt_one.trans_le hm'
  have hx : 1 ≤ (m:ℝ)^δ := Real.one_le_rpow hm' hd.le
  have hx' : ((m:ℝ)^δ)^2 ≤ (m:ℝ)^ε := by
    rw [sq, ← Real.rpow_add hm0]
    exact Real.rpow_le_rpow_of_exponent_le hm' (by linarith only [hd, hε])
  have hscale := (mul_le_mul_of_nonneg_left hx'
    (show 0 ≤ 1/2 * Real.sqrt m by positivity)).trans hb
  have he := (a.compare hY hF hj (show 0 < Real.sqrt m * (m:ℝ)^δ by positivity)).trans
    (cutoff_cost hm0 hx (by norm_num) hJ hK hL hscale)
  have hflat' := hflat.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hm' (show 1-β ≤ 1-δ by linarith only [hβ])) hC.le)
  rw [add_mul, Real.rpow_sub hm0, Real.rpow_one]
  rw [Real.rpow_sub hm0, Real.rpow_one] at hflat'
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add he hflat')

/-- The normalization of the offers is removed at no cost, since the coordinates are centred. -/
lemma mixedBound_of_normalized {σ : Law} {δ C : ℝ} (h0 : ∀ᵐ P ∂σ, P 0 = 0)
    (hc : ∀ i : ℤ, Integrable (fun P : Profile ℝ => P i) σ ∧ (∫ P : Profile ℝ, P i ∂σ) = 0)
    (h : ∀ m : ℕ, 1 ≤ m → ∀ a : Test m,
      Integrable a.prod σ ∧ |∫ P, a.prod P ∂σ| ≤ C * (m:ℝ) ^ (1-δ)) : MixedBound σ δ C := by
  intro m k hk hkm I hI sub f
  let r := I.sup' hI f
  let a : Test m := ⟨k, hk, hkm, I, hI, sub, fun i => f i - r,
    (sup_shift hI f r).trans (sub_self r)⟩
  obtain ⟨ha, hbound⟩ := h m (hk.trans hkm) a
  have shift (P : Profile ℝ) : offered I hI a.f P = offered I hI f P - r := by
    unfold offered
    change (I.sup' hI fun i => P i + (f i - r)) = _
    simp only [← add_sub_assoc]
    exact sup_shift hI (fun i => P i + f i) r
  have heq : (fun P : Profile ℝ => P k * offered I hI f P) =ᵐ[σ]
      (fun P => a.prod P + P k * r) := by
    filter_upwards [h0] with P hP
    change P k * _ = (offered I hI a.f P - P 0) * (P k - P 0) + P k * r
    rw [shift P, hP]
    ring
  obtain ⟨hi, hz⟩ := hc (k:ℤ)
  have hc' := hi.mul_const r
  refine ⟨(ha.add hc').congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_add ha hc', integral_mul_const, hz, zero_mul, add_zero]
  exact hbound

/-- All sizes, once the sizes m ≥ M are done. The constant depends on M, K and C only. -/
lemma mixedBound_of_large {σ : Law} [IsProbabilityMeasure σ] {K C δ : ℝ} {M : ℕ}
    (h0 : ∀ᵐ P ∂σ, P 0 = 0)
    (hc : ∀ i : ℤ, Integrable (fun P : Profile ℝ => P i) σ ∧ (∫ P : Profile ℝ, P i ∂σ) = 0)
    (hK : 0 < K) (hd : 0 < δ) (hs : ∀ m : ℕ, 1 ≤ m → Fourth σ id m K)
    (hl : ∀ m : ℕ, M ≤ m → 1 ≤ m → ∀ a : Test m, |∫ P, a.prod P ∂σ| ≤ C * (m:ℝ) ^ (1-δ)) :
    MixedBound σ δ (max C ((1+K*(M:ℝ)) * (M:ℝ)^δ)) := by
  refine mixedBound_of_normalized h0 hc fun m hm a => ⟨a.integrable (hs m hm), ?_⟩
  rcases le_total M m with h | h
  · exact (hl m h hm a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have h' : (m:ℝ) ≤ M := by exact_mod_cast h
    exact ((a.small (hs m hm)).trans (finite_range hm' h' hK hd)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end TetrominoDeposition.Mix.Subtract
