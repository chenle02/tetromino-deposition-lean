/-
Le Chen. Counts, deterministic budgets and the remaining failure probability. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.SteerLevel
public import TetrominoDeposition.Ages.SteerSeries
public import TetrominoDeposition.Ages.SteerCost
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

structure SteerPlan (a M H k K cap : ℝ) where
  J : ℕ
  L : ℝ
  C : ℝ
  hL : 1 ≤ L
  hC : 0 < C
  count : ∀ i, 2 ≤ k*steerCount J i/2
  err : ∀ i : ℕ, ∀ w R : ℝ, 0 < w → k*steerCount J i*w/4 ≤ R →
    steerCount J i*K*Real.exp (-k*(L*((i:ℝ)+1))) +
      ((K*w)^2 + steerCount J i*(tailMomentConstant k K*w)^2)/R^2 ≤
        1/(48*((i:ℝ)+1)*(i+2))
  costs : ∀ i : ℕ, let n : ℝ := steerCount J i
    n ≤ C*((i:ℝ)+1)^3 ∧ n*(L*(i+1)) ≤ C*((i:ℝ)+1)^3 ∧
    steeringNoiseCost a M H (1+k*n/(2*cap)) ≤ C*((i:ℝ)+1)^3

variable {a M H k K cap : ℝ}

lemma steer_plan (ha : 0 < a) (hM : 0 < M) (hH : 0 < H)
    (hk : 0 < k) (hK : 0 < K) (hc : 0 < cap) :
    Nonempty (SteerPlan a M H k K cap) := by
  obtain ⟨J,L,hL,hJ⟩ := steer_grid_params hk hK (tailMomentConstant_pos k K)
  obtain ⟨C,hC,hc'⟩ := steer_cost ha hM hH hk hc hL J
  exact ⟨J,L,C,hL,hC,fun i => (hJ i).2.1,fun i => (hJ i).2.2,hc'⟩

def steerRisk (i : ℕ) : ℝ := 5/48 + 1/(48*((i:ℝ)+1))

lemma steerRisk_step (i : ℕ) :
    steerRisk (i+1) + 1/(48*((i:ℝ)+1)*(i+2)) = steerRisk i := by
  unfold steerRisk
  rw [Nat.cast_succ,show (i:ℝ)+1+1 = i+2 by ring]
  field_simp
  ring

def Reach (X : Diagram Ω) (P : SteerPlan a M H k K cap) (u θ : ℝ) (i : ℕ) (r D w : ℝ) : Prop :=
  ∃ t ∈ Icc 0 (P.C*steerSeries θ i*(r+D)), ∃ B ∈ Icc 0 (P.C*steerSeries θ i*D),
    ∃ m : ℝ, ∀ x : ℤ, |(x:ℝ)-m| ≤ k*steerCount P.J i*w/2 →
      X.law.real (X.failure 0 t u B x 0) ≤ steerRisk i

end Diagram

end TetrominoDeposition.Ages
