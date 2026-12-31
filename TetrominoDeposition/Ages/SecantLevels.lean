/-
Le Chen. Ordered points at prescribed derivative levels. Book, Chapter 14.
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {K : ℝ → ℝ} {U m : ℝ}

/-- Choose one point for each derivative level. Monotonicity puts all
chosen points in strict order even without uniqueness at a fixed level. -/
lemma secant_pick (hv : ConvexOn ℝ (Icc 0 U) K)
    (hd : ∀ x ∈ Icc 0 U, DifferentiableAt ℝ K x) (hU : 0 < U)
    (hz : deriv K 0 = 0) (hm : m ≤ deriv K U) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (Icc 0 m) ∧
      ∀ r ∈ Icc 0 m, g r ∈ Icc 0 U ∧ deriv K (g r) = r := by
  have hp (r : ℝ) : ∃ x : ℝ, r ∈ Icc 0 m → x ∈ Icc 0 U ∧ deriv K x = r := by
    by_cases hr : r ∈ Icc 0 m
    · obtain ⟨x,hx,he⟩ := exists_hasDerivWithinAt_eq_of_ge_of_le
        (f := K) (f' := deriv K) hU.le (fun t ht => (hd t ht).hasDerivAt.hasDerivWithinAt)
        (hz.le.trans hr.1) (hr.2.trans hm)
      exact ⟨x,fun _ => ⟨hx,he⟩⟩
    exact ⟨0,fun h => (hr h).elim⟩
  choose g hg using hp
  refine ⟨g,?_,hg⟩
  intro x hx y hy hxy
  refine lt_of_not_ge fun h => hxy.not_ge ?_
  exact (hg y hy).2.ge.trans ((hv.monotoneOn_deriv hd (hg y hy).1 (hg x hx).1 h).trans_eq
    (hg x hx).2)

def secantLevel (m : ℝ) (j : ℕ) := m * (2:ℝ)^(-(j:ℝ))

lemma secantLevel_mem (hm : 0 < m) (j : ℕ) : secantLevel m j ∈ Ioc 0 m := by
  refine ⟨mul_pos hm (Real.rpow_pos_of_pos two_pos _),mul_le_of_le_one_right hm.le ?_⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg _))

lemma secantLevel_succ (m : ℝ) (j : ℕ) : secantLevel m (j+1) = secantLevel m j / 2 := by
  rw [secantLevel,secantLevel,Nat.cast_succ,neg_add,Real.rpow_add two_pos,Real.rpow_neg_one]
  ring

/-- The auxiliary point w lies between the middle and right endpoints. -/
lemma secant_levels (hv : ConvexOn ℝ (Icc 0 U) K)
    (hd : ∀ x ∈ Icc 0 U, DifferentiableAt ℝ K x) (hU : 0 < U)
    (hz : deriv K 0 = 0) (hm : 0 < m) (hb : m ≤ deriv K U) :
    ∃ u β : ℕ → ℝ, ∀ j : ℕ, ∃ w : ℝ,
      let r := secantLevel m j
      0 < u (j+1) ∧ u (j+1) < β j ∧ β j < w ∧ w < u j ∧ u j ≤ U ∧
      deriv K (u (j+1)) = r/2 ∧ deriv K (β j) = 3*r/4 ∧
      deriv K w = 7*r/8 ∧ deriv K (u j) = r := by
  obtain ⟨g,hg,he⟩ := secant_pick hv hd hU hz hb
  refine ⟨fun j => g (secantLevel m j), fun j => g (3*secantLevel m j/4), fun j => ?_⟩
  let r := secantLevel m j
  have hr : r ∈ Ioc 0 m := secantLevel_mem hm j
  have h₀ : (0:ℝ) ∈ Icc 0 m := left_mem_Icc.mpr hm.le
  have h₁ : r/2 ∈ Icc 0 m := by constructor <;> linarith only [hr.1,hr.2]
  have h₂ : 3*r/4 ∈ Icc 0 m := by constructor <;> linarith only [hr.1,hr.2]
  have h₃ : 7*r/8 ∈ Icc 0 m := by constructor <;> linarith only [hr.1,hr.2]
  have h₄ : r ∈ Icc 0 m := ⟨hr.1.le,hr.2⟩
  refine ⟨g (7*r/8),?_⟩
  simp only [secantLevel_succ]
  exact ⟨(he _ h₀).1.1.trans_lt (hg h₀ h₁ (half_pos hr.1)),
    hg h₁ h₂ (by linarith only [hr.1]), hg h₂ h₃ (by linarith only [hr.1]),
    hg h₃ h₄ (by linarith only [hr.1]), (he _ h₄).1.2,
    (he _ h₁).2,(he _ h₂).2,(he _ h₃).2,(he _ h₄).2⟩

end TetrominoDeposition.Ages.Diagram
