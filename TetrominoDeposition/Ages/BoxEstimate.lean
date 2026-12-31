/-
Le Chen. Removing the grid and the one-step restriction on the path penalty. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.BoxTail
public import TetrominoDeposition.Ages.SafeTail
public import TetrominoDeposition.Ages.GridLimit
public import TetrominoDeposition.Ages.GridPair
public import TetrominoDeposition.Ages.TestDrift
import Mathlib.Tactic.Linarith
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

variable {u r l ξ B ε : ℝ}

lemma box_tail (h : LineInput.{v}) (hk : X.KernelInput)
    (hg : X.GridBound u r l ξ B ε) (hc : ε * Real.exp 7 * crossSum 1 ≤ 1)
    (hl : 0 < l) (hB : 4 ≤ B) (hp : |u+l| ≤ 2) (hm : |u-l| ≤ 2) :
    X.BoxTail u r l ξ B := by
  intro e s hs he z F hF
  refine grid_limit h hk hs.1 he hp hm hB fun n =>
    safe_tail h hk hg hc hl (by linarith only [hB]) ?_ ?_ (zero_mem_suffixGrid s n) hF z
  · intro p h'
    have h₁ := suffixGrid_bounds hs.1 h'
    exact ⟨h₁.1,h₁.2.trans he⟩
  · exact fun _ hp' => (suffixGrid_bounds hs.1 hp').2.trans hs.2

variable {a c C η δ H : ℝ} {N : ℕ}

theorem box_estimate (h : LineInput.{v}) (hk : X.KernelInput) (hq : X.Quantiles a)
    (hb : X.ScoreBounds a c C) (ht : X.TestAt η u r l H)
    (ha : a ≤ 1/4) (hu : |u| ≤ a) (hl : l ∈ Ioc 0 1) (hr : 0 < r) (hH : 1 ≤ H)
    (hδ : δ ∈ Ioo 0 1) (hd : 9*δ < 1) (hη : η < δ^4)
    (hN : 10 ≤ N) (hs : 65/δ ≤ N) (hc : crossCost δ N * Real.exp 7 * crossSum 1 ≤ 1) :
    ∃ ξ : ℝ, (u = 0 → ξ = 0) ∧ X.BoxTail u r l ξ (N*H) := by
  have hH' : 0 < H := zero_lt_one.trans_le hH
  obtain ⟨d,hz,hp,hm⟩ := test_drift h hk hq hb ht hu hl hr hH' hδ hd hη
  have hk' : 65*(H/δ) ≤ N*H :=
    (show 65*(H/δ) = 65/δ*H by ring).trans_le (mul_le_mul_of_nonneg_right hs hH'.le)
  have hg := grid_pair h hk ht hr.le hl.1 hH' (by omega : 0 < N) hδ.1.le hd hp hm hk'
  have hn : 10 ≤ (N:ℝ) := by exact_mod_cast hN
  have hB : 4 ≤ (N:ℝ)*H := by
    linarith only [hn,mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  refine ⟨d,hz,box_tail h hk hg hc hl.1 hB ?_ ?_⟩ <;>
    rw [abs_le] <;> constructor <;>
    linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,ha,hl.1,hl.2]

end Diagram

end TetrominoDeposition.Ages
