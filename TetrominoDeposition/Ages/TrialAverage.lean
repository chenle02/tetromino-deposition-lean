/-
Le Chen. The expected variation over the first successful division and the final failure.
Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PieceIntegral
public import TetrominoDeposition.Ages.FailureVariation
public import TetrominoDeposition.Ages.CommonBound
public import TetrominoDeposition.Ages.FirstSuccess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T r z γ M L θ cap H k K B P : ℝ} {N : ℕ} {x y : ℤ} {ω : Ω}

lemma trial_average {b D : ℝ} (hc : 0 < c) (hC : 0 < C) (hM : 0 < M) (hK : 0 < K)
    (hb : 0 < b) (hD : 0 < D) (a θ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop, ∀ {Ω : Type v} [MeasurableSpace Ω]
      {X : Diagram Ω} {u : ℝ} {N : ℕ}, LineInput.{v} → X.KernelInput →
      X.ScoreBounds a c C → X.GradientInput a M → |u| ≤ a → 1 ≤ T → 1 ≤ N →
      (N:ℝ) ≤ K*T → 1 ≤ X.envelope u θ T →
      X.CommonBound u T b (D*X.envelope u θ T) N →
      ∀ z : ℝ, 0 ≤ z →
        (N:ℝ)*X.ageDistance u (T+z) T ≤ 2*(X.mean (T+z) u-X.mean z u-X.mean T u)
          + A*X.envelope u θ T := by
  obtain ⟨L,hL,hf⟩ := failure_changed.{v} hc hC hM a
  obtain ⟨A,hA,havg⟩ := first_success.{v} hb (by positivity : 0 < 8*D)
    (by positivity : 0 < L*(2+K)^4)
  refine ⟨A+8,by positivity,?_⟩
  filter_upwards [havg] with T hav
  intro Ω _ X u N h hk hs hg hu hT hN hNK hB hsuccess z hz
  obtain ⟨hi,he⟩ := center_charge h hs hu hT hz θ N
  let B := X.envelope u θ T
  let E := fun j : ℕ => X.reversal z T u (j*(D*B)) N
  have ht := zero_le_one.trans hT
  have hb' : 0 < B := zero_lt_one.trans_le hB
  have hread (j : ℕ) : X.Reads (X.future z) (E j) := reversal_read h hk hz ht u _ N
  have hmono : Monotone E := fun _ _ hj => X.reversal_mono z T u N
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity))
  have hmean : (∫ ω, X.centerCharge u T z N ω ∂X.law) ≤ A*B := by
    refine hav (E := E) hB hi hmono
      (fun j => (hread j).nullSet (X.clock_cut h z).2.1) (hsuccess z hz) ?_ ?_ ?_
    · refine (piece_integral h hk hg hu hz ht hN hi (hread 1)
        (show E 1 ⊆ X.reversal z T u ((1:ℕ)*(D*B)) N from Subset.rfl)).trans_eq ?_
      unfold B
      push_cast
      ring
    · intro j _
      have hr : X.Reads (X.future z) (E (j+1) \ E j) :=
        (hread _).inter (hread _).compl
      have hsub : E (j+1) \ E j ⊆ X.reversal z T u (((j+1:ℕ):ℝ)*(D*B)) N :=
        sdiff_subset
      refine (piece_integral h hk hg hu hz ht hN hi hr hsub).trans_eq ?_
      unfold B
      push_cast
      ring
    · intro j
      refine le_trans (integral_mono hi.integrableOn
        (X.badCharge_integrable h u T z N).integrableOn (X.centerCharge_le u T z N))
        ((hf h hk hs hg hu hT hz N _ (hread j).compl).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [mul_assoc L,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith only [hT,hNK] : 1+T+N ≤ (2+K)*T) _) hL.le
  unfold B at hmean
  linarith only [he,hmean]

end Diagram

end TetrominoDeposition.Ages
