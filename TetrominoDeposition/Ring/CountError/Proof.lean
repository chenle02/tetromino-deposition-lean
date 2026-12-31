/-
Le Chen. Row 6C: proof of `Ring.CountError` from the line variance input.
-/
module

public import TetrominoDeposition.Ring.CountError.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.Ring

open Graphical Crossover

namespace CountError

/-- The comparison in one line: √t / W ≤ (K/k) t^(-η) once k t^(1/2+η) ≤ K W. -/
lemma ratio_le {t W k K η : ℝ} (ht : 0 < t) (hk : 0 < k) (hK : 0 < K)
    (h : k * t ^ (1/2 + η) ≤ K * W) :
    Real.sqrt t / W ≤ K / k * t ^ (-η) := by
  have hp : 0 < k * t ^ (1/2 + η) := mul_pos hk (Real.rpow_pos_of_pos ht _)
  have hW : 0 < W := by
    by_contra hw
    have : K * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le (not_lt.1 hw)
    linarith
  rw [div_le_iff₀ hW, Real.sqrt_eq_rpow, Real.rpow_neg ht.le]
  have e : t ^ (1/2 + η) = t ^ (1/2:ℝ) * t ^ η := Real.rpow_add ht _ _
  have htη : 0 < t ^ η := Real.rpow_pos_of_pos ht _
  rw [e] at h
  have key : t ^ (1/2:ℝ) * k ≤ K * W * (t ^ η)⁻¹ := by
    rw [le_mul_inv_iff₀ htη]
    linarith
  calc t ^ (1/2:ℝ) = t ^ (1/2:ℝ) * k / k := by field_simp
    _ ≤ K * W * (t ^ η)⁻¹ / k := div_le_div_of_nonneg_right key hk.le
    _ = K / k * (t ^ η)⁻¹ * W := by ring

end CountError

open CountError in
theorem countError : CountError.{u} := by
  intro α B hin
  obtain ⟨Ω, _, P, _, N, M, H, _, _, ⟨k, K, s, hk, hK, hs, hb⟩, ⟨η, k', s', hη, hk', hs', hn⟩⟩ := hin
  have ev : ∀ᶠ t in atTop, 0 ≤ Real.sqrt t / (B t)^2 ∧
      Real.sqrt t / (B t)^2 ≤ K / k' * t ^ (-η) := by
    filter_upwards [eventually_ge_atTop (max s s')] with t ht
    have hts : s ≤ t := le_trans (le_max_left _ _) ht
    have hts' : s' ≤ t := le_trans (le_max_right _ _) ht
    have tpos : 0 < t := lt_of_lt_of_le one_pos (hs.trans hts)
    have up := ((hb t hts).2).2
    have h := (hn t hts').trans up
    exact ⟨div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _), ratio_le tpos hk' hK h⟩
  have lim : Tendsto (fun t : ℝ => K / k' * t ^ (-η)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hη).const_mul (K / k')
  have a : Tendsto (fun t => Real.sqrt t / (B t)^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (ev.mono fun _ h => h.1) (ev.mono fun _ h => h.2)
  refine ⟨a, fun ε hε => ?_⟩
  obtain ⟨S, hS⟩ := eventually_atTop.1 (a.eventually (ge_mem_nhds hε))
  exact ⟨S, fun L T hT eq => by simpa [eq] using hS T hT⟩

end TetrominoDeposition.Ring
