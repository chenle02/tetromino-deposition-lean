/-
Le Chen. Connecting a prefix stop to a common final time. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FlatPassFailure
public import TetrominoDeposition.Ages.PrefixBridge
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

variable {ν : Measure (Profile ℝ)} {ω : Ω} {i : ℤ} {q : ℝ}

variable {W b ζ τ Z V J U : ℝ} {x y : ℤ}

lemma prefix_link (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.Tails k K 0 t l D 0) (hl : 0 < l) (hD : 0 < D)
    (hZ : 1 ≤ Z) (he : 3*K*Real.exp (-k*Z) ≤ 1/4)
    (hτ : 0 ≤ τ) (hw : W+4*Z*D/l ≤ V)
    (hh : ∀ i : ℤ, |(i:ℝ)| ≤ V → 3/4 ≤ X.law.real (X.success 0 τ 0 B i 0))
    {s : ℝ} (hs : s ∈ Icc 0 t) (hx : |(x:ℝ)-y| ≤ W) :
    1/2 ≤ X.law.real (X.success s (τ+t-s) 0 (B+Z*D) x y) := by
  have hp := sub_nonneg.mpr hs.2
  have hZ₀ := zero_lt_one.trans_le hZ
  rw [add_sub_assoc]
  refine prefix_bridge h hk hs.1 hτ hp (by positivity : 0 ≤ 4*Z*D/l) ?_ ?_
  · intro i hi
    refine hh _ ?_
    rw [Int.cast_sub,Int.cast_sub]
    exact (abs_sub _ _).trans ((add_le_add hx hi).trans hw)
  refine le_trans ?_ ((flat_pass_failure h hk ht ⟨hp,sub_le_self _ hs.1⟩ hl hD Z hZ).trans he)
  refine measureReal_mono (compl_subset_compl.mpr ?_)
  rintro ω ⟨i,q,hq,hh',hi⟩
  exact ⟨i,q,hq,hh',(le_div_iff₀' hl).mpr hi⟩

end Diagram

end TetrominoDeposition.Ages
