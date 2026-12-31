/-
Le Chen. Summing over the first crossing and all its possible restart sites. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RestartSeries
public import TetrominoDeposition.Ages.StopSum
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

variable {G : Finset ℝ} {A : G → Set Ω} {D : Set Ω} {S : G → ℤ → Set Ω} {e z ε : ℝ}

lemma restart_stop (h : LineInput.{v}) (ha : ∀ p : G, X.Reads (X.future (e-p)) (firstOn A p))
    (hs : ∀ (p : G) i, X.Reads (X.past (e-p)) (S p i))
    (hd : ∀ᵐ ω ∂X.law, ω ∈ D →
      ∃ p, ω ∈ firstOn A p ∧ 0 < (p:ℝ) ∧ ∃ i, ω ∈ S p i)
    (hi : ∀ p : G, 0 < (p:ℝ) → ∀ i, X.law.real (S p i) ≤
      Real.exp 6 * Real.exp (-(z-7+|(i:ℝ)|/2)))
    (hb : X.law.real (⋃ p, A p) ≤ ε)
    (hc : ε * Real.exp 7 * crossSum 1 ≤ 1) :
    X.law.real D ≤ Real.exp 6 * Real.exp (-z) := by
  let M := Real.exp 6 * Real.exp (-z) * Real.exp 7 * crossSum 1
  have hm (p : G) := (ha p).nullSet (X.clock_cut h _).2.1
  have hM : 0 ≤ M := mul_nonneg (by positivity) (crossSum_pos zero_lt_one).le
  have hn : M * ε ≤ Real.exp 6 * Real.exp (-z) := by
    have he : M * ε = Real.exp 6 * Real.exp (-z) * (ε * Real.exp 7 * crossSum 1) := by
      unfold M
      ring
    rw [he]
    exact mul_le_of_le_one_right (by positivity) hc
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hb hM).trans hn)
  refine stop_sum hm ?_ ?_
  · filter_upwards [hd] with ω hω hD
    obtain ⟨p,hp,_⟩ := hω hD
    exact ⟨p,hp⟩
  intro p
  have aux : ∀ᵐ ω ∂X.law, ω ∈ firstOn A p → ω ∈ D →
      0 < (p:ℝ) ∧ ∃ i, ω ∈ S p i := by
    filter_upwards [hd] with ω hω hp hD
    obtain ⟨q,hq,hq'⟩ := hω hD
    have he : p = q := by
      by_contra hn
      exact Set.disjoint_left.mp (firstOn_disjoint A hn) hp hq
    rwa [he]
  by_cases hp : 0 < (p:ℝ)
  · exact restart_series h (ha p) (hs p)
      (aux.mono fun _ hh h₁ h₂ => (hh h₁ h₂).2) (Real.exp_pos _).le (hi p hp)
  have he : firstOn A p ∩ D =ᵐ[X.law] ∅ := by
    filter_upwards [aux] with ω hh
    exact iff_of_false (fun hω => hp (hh hω.1 hω.2).1) (notMem_empty _)
  rw [measureReal_def,measure_congr he,measure_empty,ENNReal.toReal_zero]
  exact mul_nonneg hM measureReal_nonneg

end Diagram

end TetrominoDeposition.Ages
