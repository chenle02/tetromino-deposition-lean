/-
Le Chen. The two tilted speed bounds cancel the deterministic drift. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ChainTail
public import TetrominoDeposition.Ages.ChainSpeed
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u r l ξ B D w : ℝ}

def Decay (D : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → chainCost^k * Real.exp (-(k*D)/2) ≤ 1/2

lemma chain_quarter (h : LineInput.{v}) (hk : X.KernelInput)
    (hb : X.ScoreBounds a c C) (hC : 0 < C) (ht : X.BoxTail u r l ξ B)
    (hr : 0 < r) (hl : l ∈ Ioc 0 1) (hB : 0 < B)
    (hu : |u| ≤ a) (hw : |w-u| ≤ l/4) (hD : Decay D) :
    r * (X.speed w - (X.speed u+(w-u)*ξ)) ≤ D*B := by
  have hw' : |w| ≤ a+1 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
      (abs_le.mp hw).1,(abs_le.mp hw).2,hl.2]
  refine chain_speed hb hw' hC hr fun k h₁ => ?_
  have hf : ∀ i ∈ ({0} : Finset ℤ), ∀ j ∈ ({0} : Finset ℤ), (i:ℝ)-j ≤ B/l := by
    simpa using (div_pos hB hl.1).le
  rw [← mul_assoc]
  refine (measureReal_mono ?_).trans
    ((chain_tail h hk ht hr.le hl.1 hB hw k (k*D) {0} hf).trans (hD k h₁))
  exact fun _ hω => ⟨0,Finset.mem_singleton_self _,hω⟩

lemma chain_curvature (h : LineInput.{v}) (hk : X.KernelInput)
    (hb : X.ScoreBounds a c C) (hC : 0 < C) (ht : X.BoxTail u r l ξ B)
    (hr : 0 < r) (hl : l ∈ Ioc 0 1) (hB : 0 < B)
    (hu : |u| ≤ a) (hD : Decay D) :
    r * X.curvature u (l/4) ≤ D*B := by
  have hp : |u+l/4-u| ≤ l/4 := by
    rw [abs_le]
    constructor <;> linarith only [hl.1]
  have hm : |u-l/4-u| ≤ l/4 := by
    rw [abs_le]
    constructor <;> linarith only [hl.1]
  unfold curvature
  linarith only [chain_quarter h hk hb hC ht hr hl hB hu hp hD,
    chain_quarter h hk hb hC ht hr hl hB hu hm hD]

end Diagram

end TetrominoDeposition.Ages
