/-
Le Chen. Two finite laws on `Profile ℝ` agree once they agree on bounded
continuous tests of finitely many coordinates: cut a profile to [-k, k],
let k → ∞ by dominated convergence, and use Mathlib's uniqueness from
bounded continuous tests. Used for the laws in `SlopeInvariant` (I2, I4).
-/
module

public import TetrominoDeposition.Speed.ProfileDynamics
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical

/-- A profile cut to [-k, k], zero outside. -/
def cutTo (k : ℕ) (P : Profile ℝ) : Profile ℝ :=
  fun i => if i ∈ Finset.Icc (-(k:ℤ)) k then P i else 0

lemma cutTo_continuous (k : ℕ) : Continuous (cutTo k) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ Finset.Icc (-(k:ℤ)) k
  · simp only [cutTo, if_pos hi]; exact continuous_apply i
  · simp only [cutTo, if_neg hi]; exact continuous_const

lemma cutTo_local (k : ℕ) (P Q : Profile ℝ)
    (h : EqOn P Q (Finset.Icc (-(k:ℤ)) k : Set ℤ)) : cutTo k P = cutTo k Q := by
  funext i
  by_cases hi : i ∈ Finset.Icc (-(k:ℤ)) k
  · simp only [cutTo, if_pos hi, h (Finset.mem_coe.2 hi)]
  · simp only [cutTo, if_neg hi]

lemma cutTo_tendsto (P : Profile ℝ) : Tendsto (fun k => cutTo k P) atTop (𝓝 P) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_ge_atTop i.natAbs] with k hk
  have hi : i ∈ Finset.Icc (-(k:ℤ)) k := by
    rw [Finset.mem_Icc]; omega
  simp only [cutTo, if_pos hi]

/-- Equality of finite laws from bounded continuous cylinder tests. -/
theorem law_eq_of_cylinder {μ ν : Measure (Profile ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ G : Profile ℝ → ℝ, Continuous G → (∃ M : ℝ, ∀ P, |G P| ≤ M) →
      (∃ J : Finset ℤ, ∀ P Q, EqOn P Q (J : Set ℤ) → G P = G Q) →
      ∫ P, G P ∂μ = ∫ P, G P ∂ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hk (k : ℕ) : ∫ P, f (cutTo k P) ∂μ = ∫ P, f (cutTo k P) ∂ν :=
    h _ (f.continuous.comp (cutTo_continuous k))
      ⟨‖f‖, fun P => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _⟩
      ⟨Finset.Icc (-(k:ℤ)) k, fun P Q hPQ => by simp only [cutTo_local k P Q hPQ]⟩
  have lim (m : Measure (Profile ℝ)) [IsFiniteMeasure m] :
      Tendsto (fun k => ∫ P, f (cutTo k P) ∂m) atTop (𝓝 (∫ P, f P ∂m)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun k => (f.continuous.comp (cutTo_continuous k)).aestronglyMeasurable)
      (integrable_const _) (fun k => Eventually.of_forall fun P => f.norm_coe_le_norm _)
      (Eventually.of_forall fun P => (f.continuous.tendsto P).comp (cutTo_tendsto P))
  exact tendsto_nhds_unique ((lim μ).congr hk) (lim ν)

end TetrominoDeposition.Speed
