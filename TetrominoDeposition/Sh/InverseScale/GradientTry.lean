/-
Le Chen. T:sh-order. One attempt at a common input: the slab is cut into j pieces, the
rule for the right runs backwards from 0 and the rule for the left from m (Chapter 20).
-/
module

public import TetrominoDeposition.Sh.InverseScale.GradientStart
public import TetrominoDeposition.Sh.InverseScale.GradientTails
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell

universe u

attribute [local instance] wordSpace wordDiscrete

/-- One of the two paths moves too little or loses too much. -/
def miss (f : Bool → Counts → List ℤ) (s : Time) (v B A a : ℝ) (m j : ℕ) : Set Counts :=
  ({n | 1 * ((chain (f true) s n j 0).sum : ℝ) ≤ a * (j * B ^ 2)} ∪
    {n | -1 * ((chain (f false) s n j m).sum : ℝ) ≤ a * (j * B ^ 2)}) ∪
  ({n | A * (j * B) ≤ j * (s * v) - reward 1 (chain (f true) s n j 0)} ∪
    {n | A * (j * B) ≤ j * (s * v) - reward 1 (chain (f false) s n j m)})

lemma miss_meas {f : Bool → Counts → List ℤ} (hf : ∀ dir, Measurable (f dir)) (s : Time)
    (v B A a : ℝ) (m j : ℕ) : MeasurableSet (miss f s v B A a m j) := by
  have h₁ (dir : Bool) (y : ℤ) (e : ℝ) :
      Measurable fun n => e * ((chain (f dir) s n j y).sum : ℝ) :=
    (measurable_from_top (f := fun w : List ℤ => e * (w.sum : ℝ))).comp (chain_meas (hf dir) s j y)
  have h₂ (dir : Bool) (y : ℤ) :
      Measurable fun n => (j : ℝ) * (s * v) - reward 1 (chain (f dir) s n j y) :=
    (measurable_from_top (f := fun w : List ℤ => (j : ℝ) * (s * v) - reward 1 w)).comp
      (chain_meas (hf dir) s j y)
  exact ((measurableSet_le (h₁ _ _ _) measurable_const).union
    (measurableSet_le (h₁ _ _ _) measurable_const)).union
    ((measurableSet_le measurable_const (h₂ _ _)).union
      (measurableSet_le measurable_const (h₂ _ _)))

/-- The probability of a miss, from the four tails. -/
lemma miss_prob {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {f : Bool → Counts → List ℤ} {s : Time} {v B A a x : ℝ} {m j : ℕ}
    (h₁ : ∀ y, P.real {ω | 1 * ((chain (f true) s (N ω) j y).sum : ℝ) ≤ a * (j * B ^ 2)} ≤ x ∧
      P.real {ω | A * (j * B) ≤ j * (s * v) - reward 1 (chain (f true) s (N ω) j y)} ≤ x)
    (h₂ : ∀ y, P.real {ω | -1 * ((chain (f false) s (N ω) j y).sum : ℝ) ≤ a * (j * B ^ 2)} ≤ x ∧
      P.real {ω | A * (j * B) ≤ j * (s * v) - reward 1 (chain (f false) s (N ω) j y)} ≤ x) :
    P.real (N ⁻¹' miss f s v B A a m j) ≤ 4 * x := by
  let A₁ := {ω | 1 * ((chain (f true) s (N ω) j 0).sum : ℝ) ≤ a * (j * B ^ 2)}
  let A₂ := {ω | -1 * ((chain (f false) s (N ω) j m).sum : ℝ) ≤ a * (j * B ^ 2)}
  let A₃ := {ω | A * (j * B) ≤ j * (s * v) - reward 1 (chain (f true) s (N ω) j 0)}
  let A₄ := {ω | A * (j * B) ≤ j * (s * v) - reward 1 (chain (f false) s (N ω) j m)}
  have u₀ : P.real ((A₁ ∪ A₂) ∪ (A₃ ∪ A₄)) ≤ _ := measureReal_union_le _ _
  have u₁ : P.real (A₁ ∪ A₂) ≤ _ := measureReal_union_le _ _
  have u₂ : P.real (A₃ ∪ A₄) ≤ _ := measureReal_union_le _ _
  have b₁ : P.real A₁ ≤ x := (h₁ 0).1
  have b₂ : P.real A₂ ≤ x := (h₂ m).1
  have b₃ : P.real A₃ ≤ x := (h₁ 0).2
  have b₄ : P.real A₄ ≤ x := (h₂ m).2
  change P.real ((A₁ ∪ A₂) ∪ (A₃ ∪ A₄)) ≤ 4 * x
  linarith

/-- Without a miss the variation has the bound with loss of the order of j heights. -/
lemma hit_bound {n : Counts} (hn : good n) {f : Bool → Counts → List ℤ} {s T : Time}
    {v B B' A a : ℝ} {m j : ℕ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hT : (j : Time) * s = T) (hB : B' ≤ B)
    (hj : B ^ 2 ≤ j * B' ^ 2) (hm : (m : ℝ) ≤ 2 * a * B ^ 2)
    (hr : ∀ (dir : Bool) (y : ℤ), ∃ q, Route n (marks full) 0 y (Ioc 0 (j * s))
      (chain (f dir) s n j y) (y + (chain (f dir) s n j y).sum) q)
    (h : n ∉ miss f s v B' A a m j) :
    ∃ x : ℤ, ∀ F : Profile ℝ,
      let U := fun i : ℕ => run 1 n full 0 F T i - flat n T i
      (∑ i ∈ Finset.range m, |U (i + 1) - U i|) ≤ U 0 + U m - 2 * F x +
        4 * (2 * A * B * j + max (flat n T 0 - T * v) 0 + max (flat n T m - T * v) 0) := by
  simp only [miss, mem_union, mem_ofPred_eq, not_or, not_le] at h
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
  have a₁ := mul_le_mul_of_nonneg_left hj ha
  have r₁ := hr true 0
  have r₂ := hr false m
  rw [hT] at r₁ r₂
  have hx : (m : ℤ) + (chain (f false) s n j m).sum ≤ 0 + (chain (f true) s n j 0).sum := by
    have : (m : ℝ) + ((chain (f false) s n j m).sum : ℝ) ≤
        0 + ((chain (f true) s n j 0).sum : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨x, H⟩ := variation_le hn r₁ r₂ hx
  refine ⟨x, fun F => (H F).trans ?_⟩
  have eT : (j : ℝ) * (s * v) = T * v := by
    rw [← hT]
    push_cast
    ring
  have a₂ : A * (j * B') ≤ A * (j * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg j)) hA
  rw [eT] at h₃ h₄
  have m₁ := le_max_left (flat n T 0 - T * v) 0
  have m₂ := le_max_left (flat n T m - T * v) 0
  have e : 2 * A * B * j = 2 * (A * (j * B)) := by ring
  rw [e]
  linarith

/-- The first success comes after as many failures as attempts before it. -/
lemma first_success {J : ℕ} (E : ℕ → Prop) [DecidablePred E] (h : ∃ j ∈ Finset.Icc 1 J, ¬E j) :
    ∃ j ∈ Finset.Icc 1 J, ¬E j ∧
      (j : ℝ) ≤ 1 + ∑ i ∈ Finset.Icc 1 J, if E i then (1 : ℝ) else 0 := by
  classical
  have hs := Nat.find_spec h
  set j := Nat.find h
  refine ⟨j, hs.1, hs.2, ?_⟩
  have hj := Finset.mem_Icc.mp hs.1
  have before (i : ℕ) (hi : i ∈ Finset.Ico 1 j) : E i := by
    have hi := Finset.mem_Ico.mp hi
    by_contra hh
    exact Nat.find_min h hi.2 ⟨Finset.mem_Icc.mpr ⟨hi.1, hi.2.le.trans hj.2⟩, hh⟩
  have hsub : Finset.Ico 1 j ⊆ Finset.Icc 1 J := fun i hi => by
    have hi := Finset.mem_Ico.mp hi
    exact Finset.mem_Icc.mpr ⟨hi.1, hi.2.le.trans hj.2⟩
  have e : ∑ i ∈ Finset.Ico 1 j, (if E i then (1 : ℝ) else 0) = (j : ℝ) - 1 := by
    rw [Finset.sum_congr rfl fun i hi => ite_eq_left (before i hi)]
    simp [Nat.cast_sub hj.1]
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => if E i then (1 : ℝ) else 0) hsub
    fun i _ _ => by split_ifs <;> norm_num
  linarith

lemma sum_exp_le {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    ∑ i ∈ Finset.Icc 1 J, Real.exp (-(δ * i)) ≤ (1 - Real.exp (-δ))⁻¹ := by
  have r1 : Real.exp (-δ) < 1 := (Real.exp_lt_exp.mpr (by linarith)).trans_eq Real.exp_zero
  rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le r1]
  have e (i : ℕ) : Real.exp (-(δ * i)) = Real.exp (-δ) ^ i := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  simp only [e]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le r1).sum_le_tsum _
    fun i _ => pow_nonneg (Real.exp_pos _).le i

end TetrominoDeposition.Sh.InverseScale
