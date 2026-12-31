/-
Le Chen. Testing one flat path against the independent stationary profile. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.StationaryEvolve
public import TetrominoDeposition.Ages.Stationary
import Mathlib.MeasureTheory.Integral.Prod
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

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

variable {ν : Measure (Profile ℝ)} {ω : Ω} {i : ℤ} {q : ℝ}

def currentCost (X : Diagram Ω) (ν : Measure (Profile ℝ)) (p : ℝ) (ω : Ω) : ℝ :=
  ∫ P, max (-X.current p 0 (P,ω)) 0 ∂ν

lemma current_cost (h : LineInput.{v}) (hl : X.FlatLimit ν) (hv : X.Invariant ν)
    (hn : good (X.N ω)) (hd : Cell.exactDepth (X.N ω))
    (hi : Integrable (fun P => max (-X.current p 0 (P,ω)) 0) ν)
    (hs : X.HasScore 0 p 0 i 0 ω q) (hq : p*X.speed 0-z*D ≤ q)
    (hD : 0 < D) (hz : 1 ≤ z) :
    X.currentCost ν p ω ≤ (∫ P, |P i| ∂ν) + z*D := by
  have hν := hl.1
  have hj := (hv.1 i).1.abs
  have hz' := zero_lt_one.trans_le hz
  have hb : Integrable (fun P => |P i| + z*D) ν := hj.add (integrable_const _)
  have he : (∫ P, |P i| + z*D ∂ν) = (∫ P, |P i| ∂ν) + z*D := by
    rw [integral_add hj (integrable_const _),integral_const,probReal_univ,one_smul]
  refine (integral_mono_ae hi hb ?_).trans_eq he
  filter_upwards [hl.2.1] with P hP
  have hw := (evolve_output h hn hd p P 0).1 i q hs
  change max (-(X.evolve p P ω 0 - P 0 - p*X.speed 0)) 0 ≤ |P i| + z*D
  exact max_le (by linarith only [hw,hP,hq,neg_le_abs (P i)]) (by positivity)

lemma current_abs (hl : X.FlatLimit ν) (hv : X.Invariant ν) (hp : 0 ≤ p) :
    Integrable (X.currentCost ν p) X.law ∧
    (∫ z, |X.current p 0 z| ∂ν.prod X.law) = 2*(∫ ω, X.currentCost ν p ω ∂X.law) := by
  have hν := hl.1
  obtain ⟨hi,he⟩ := (hv.2 p hp).2 0
  have hj : Integrable (fun z => max (-X.current p 0 z) 0) (ν.prod X.law) :=
    hi.neg.pos_part
  refine ⟨hj.integral_prod_right,?_⟩
  have h₁ (x : ℝ) : |x| = 2*max (-x) 0+x := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx,max_eq_right (neg_nonpos.mpr hx),mul_zero,zero_add]
    rw [abs_of_nonpos hx,max_eq_left (neg_nonneg.mpr hx)]
    ring
  simp_rw [h₁]
  rw [integral_add (hj.const_mul 2) hi,integral_const_mul,he,add_zero,integral_prod_symm _ hj]
  rfl

end Diagram

end TetrominoDeposition.Ages
