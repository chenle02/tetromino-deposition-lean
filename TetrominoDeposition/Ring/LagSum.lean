/-
Le Chen. Variance of a stationary sum by successive differences and Cesàro averaging. Book,
Chapter 7.
-/
module

public import TetrominoDeposition.Ring.RateTarget
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {T : Ω → Ω}

def lag (P : Measure Ω) (X : ℕ → Ω → ℝ) (j : ℕ) := covariance (X 0) (X (j+1)) P

def lagRate (P : Measure Ω) (X : ℕ → Ω → ℝ) :=
  variance (X 0) P + 2 * ∑' j : ℕ, lag P X j

omit [IsProbabilityMeasure P] in
lemma sum_columns_l2 (hx : ∀ i, MemLp (X i) 2 P) (n : ℕ) :
    MemLp (∑ i ∈ Finset.range n, X i) 2 P := by
  rw [show (∑ i ∈ Finset.range n, X i) = fun ω => ∑ i ∈ Finset.range n, X i ω from
    funext fun ω => Finset.sum_apply _ _ _]
  exact memLp_finsetSum _ fun i _ => hx i

lemma lag_step (hx : ∀ i, MemLp (X i) 2 P)
    (ht : MeasurePreserving T P P) (hs : ∀ i, X (i+1) =ᵐ[P] X i ∘ T) (n : ℕ) :
    variance (∑ i ∈ Finset.range (n+1), X i) P - variance (∑ i ∈ Finset.range n, X i) P =
      variance (X 0) P + 2 * ∑ j ∈ Finset.range n, lag P X j := by
  have he : (∑ i ∈ Finset.range n, X (i+1)) =ᵐ[P]
      fun ω => (∑ i ∈ Finset.range n, X i) (T ω) := by
    filter_upwards [ae_all_iff.mpr hs] with ω hω
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hω i
  have hv := (variance_congr he).trans
    (ht.variance_fun_comp (sum_columns_l2 hx n).aemeasurable)
  have hm := sum_columns_l2 (X := fun i => X (i+1)) (fun i => hx (i+1)) n
  rw [Finset.sum_range_succ',add_comm _ (X 0),variance_add (hx 0) hm,hv,
    covariance_sum_right' (X := fun i => X (i+1)) (fun i _ => hx (i+1)) (hx 0),
    add_sub_cancel_right]
  rfl

lemma lag_limit (hx : ∀ i, MemLp (X i) 2 P)
    (ht : MeasurePreserving T P P) (hs : ∀ i, X (i+1) =ᵐ[P] X i ∘ T)
    (hl : Summable (lag P X)) :
    Tendsto (fun n : ℕ => variance (∑ i ∈ Finset.range n, X i) P / n)
      atTop (𝓝 (lagRate P X)) := by
  let V := fun n => variance (∑ i ∈ Finset.range n, X i) P
  have hd : Tendsto (fun n => V (n+1) - V n) atTop (𝓝 (lagRate P X)) := by
    simp only [V,lag_step hx ht hs,lagRate]
    exact (hl.hasSum.tendsto_sum_nat.const_mul 2).const_add _
  have h0 : V 0 = 0 := by simp [V]
  refine hd.cesaro.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [Finset.sum_range_sub,h0,sub_zero,mul_comm,← div_eq_mul_inv]

end TetrominoDeposition.Ring
