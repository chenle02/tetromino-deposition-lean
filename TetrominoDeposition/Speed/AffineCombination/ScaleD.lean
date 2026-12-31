/-
Le Chen. Unit A3 AffineCombination: horizon-scale bounds for `Rays.D` from the
four `Paths` moment properties and (iv) `horizon_le`/`le_horizon` lemmas. For
`m` the affine mean at physical slope `u / d`, `D X u T` is `horizonScale m` at
physical time `T / α`, so `D X u (k*T) ≤ k^(3/4) * D X u T` for `0 < T, 1 ≤ k`.
Self-contained port of the scaling lemmas (`DSize`)
without importing `AffineTails`.
-/

module

public import TetrominoDeposition.Speed.RaysAssembly.Interfaces
public import TetrominoDeposition.Speed.AffineTimesBasic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

lemma D_mul_le {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (u : ℝ)
    (hm : ∀ s, 0 ≤ s → 0 ≤ affineMean X.law X.N X.B (u / X.d) s)
    (hc : ContinuousOn (affineMean X.law X.N X.B (u / X.d)) (Ici 0))
    (ht : Tendsto (fun s => affineMean X.law X.N X.B (u / X.d) s / s ^ ((3 : ℝ) / 4))
      atTop (𝓝 0))
    {T k : ℝ} (hT : 0 < T) (hk : 1 ≤ k) :
    D X u (k * T) ≤ k ^ ((3 : ℝ) / 4) * D X u T := by
  have hα : (0 : ℝ) < (X.α : ℝ) := X.pos
  have hs : (0 : ℝ) < T / (X.α : ℝ) := div_pos hT hα
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk
  unfold D
  have heq : (k * T) / (X.α : ℝ) = k * (T / (X.α : ℝ)) := by ring
  rw [heq]
  apply horizon_le
  intro s hs_le
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le (mul_pos hk0 hs) hs_le
  have hTs : T / (X.α : ℝ) ≤ s := le_trans (le_mul_of_one_le_left hs.le hk) hs_le
  have e : (k * (T / (X.α : ℝ)) / s) ^ ((3 : ℝ) / 4) =
      k ^ ((3 : ℝ) / 4) * ((T / (X.α : ℝ)) / s) ^ ((3 : ℝ) / 4) := by
    rw [mul_div_assoc, Real.mul_rpow hk0.le (div_nonneg hs.le hs0.le)]
  rw [e, mul_assoc]
  have hsub := le_horizon hm hc ht hs hTs
  exact mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hk0.le _)

lemma one_le_D {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (u : ℝ)
    (hm : ∀ s, 0 ≤ s → 0 ≤ affineMean X.law X.N X.B (u / X.d) s)
    (hc : ContinuousOn (affineMean X.law X.N X.B (u / X.d)) (Ici 0))
    (ht : Tendsto (fun s => affineMean X.law X.N X.B (u / X.d) s / s ^ ((3 : ℝ) / 4))
      atTop (𝓝 0))
    {T : ℝ} (hT : 1 ≤ T / (X.α : ℝ)) :
    1 ≤ D X u T := by
  have hα : (0 : ℝ) < (X.α : ℝ) := X.pos
  have hs : (0 : ℝ) < T / (X.α : ℝ) := lt_of_lt_of_le one_pos hT
  exact (one_le_recordSize hm hc hs.le).trans
    (recordSize_le_horizon hm hc ht hs)

lemma eventually_one_le_D {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (u : ℝ)
    (hm : ∀ s, 0 ≤ s → 0 ≤ affineMean X.law X.N X.B (u / X.d) s)
    (hc : ContinuousOn (affineMean X.law X.N X.B (u / X.d)) (Ici 0))
    (ht : Tendsto (fun s => affineMean X.law X.N X.B (u / X.d) s / s ^ ((3 : ℝ) / 4))
      atTop (𝓝 0)) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ D X u T := by
  have hα : (0 : ℝ) < (X.α : ℝ) := X.pos
  refine Filter.eventually_atTop.mpr ⟨max 1 (X.α : ℝ), ?_⟩
  intro T hT
  have hTα : (X.α : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  exact one_le_D X u hm hc ht ((le_div_iff₀ hα).mpr (by simpa using hTα))

lemma exists_k_scale (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ C * ((k : ℝ)) ^ ((3 : ℝ) / 4) < ε * (k : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((C / ε) ^ 4)
  have hr0 : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast (show 0 < k by exact_mod_cast hr0)
  have hcε0 : (0 : ℝ) ≤ C / ε := (div_pos hC hε).le
  have hroot : (C / ε) < (k : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_lt_rpow (by positivity : (0 : ℝ) ≤ (C / ε) ^ 4) hk
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
    have hl : (((C / ε) ^ 4) ^ ((1 : ℝ) / 4)) = C / ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hcε0]
      norm_num
    rw [hl] at h1
    exact h1
  have hr4 : (k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((3 : ℝ) / 4) = (k : ℝ) := by
    rw [← Real.rpow_add hr0]
    norm_num
  refine ⟨k, hk1, ?_⟩
  have hmul := mul_lt_mul_of_pos_right hroot
    (mul_pos hε (Real.rpow_pos_of_pos hr0 ((3 : ℝ) / 4)))
  calc C * (k : ℝ) ^ ((3 : ℝ) / 4) =
      (C / ε) * (ε * (k : ℝ) ^ ((3 : ℝ) / 4)) := by field_simp
    _ < (k : ℝ) ^ ((1 : ℝ) / 4) * (ε * (k : ℝ) ^ ((3 : ℝ) / 4)) := hmul
    _ = ε * (k : ℝ) := by
      calc (k : ℝ) ^ ((1 : ℝ) / 4) * (ε * (k : ℝ) ^ ((3 : ℝ) / 4)) =
          ε * ((k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((3 : ℝ) / 4)) := by ring
        _ = ε * (k : ℝ) := by rw [hr4]

lemma nat_mul_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun T : ℝ => (k : ℝ) * T) atTop atTop := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [Filter.eventually_ge_atTop (b / (k : ℝ))] with T hT
  have h := (div_le_iff₀ hkpos).mp hT
  rw [mul_comm] at h
  exact h

end A3
end Rays
end TetrominoDeposition.Speed
