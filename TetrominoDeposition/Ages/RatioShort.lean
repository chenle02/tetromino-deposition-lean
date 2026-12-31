/-
Le Chen. Packing flat intervals with an arbitrary last remainder. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FlatThrough
public import TetrominoDeposition.Ages.FlatFluct
import Mathlib.Algebra.Order.Floor.Ring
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

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

lemma ratio_remainder (ht : 0 < t) (hp : 0 ≤ p) :
    ∃ (n : ℕ) (r : ℝ), 0 ≤ r ∧ r ≤ t ∧ p = n*t + r ∧ (n:ℝ) ≤ p/t := by
  let n := ⌊p/t⌋₊
  have hn : (n:ℝ) ≤ p/t := Nat.floor_le (div_nonneg hp ht.le)
  have he : p < ((n:ℝ)+1)*t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  exact ⟨n,p-n*t,sub_nonneg.mpr ((le_div_iff₀ ht).mp hn),
    by linarith only [he], by ring,hn⟩

lemma ratio_short (h : LineInput.{v}) (hk : X.KernelInput) (hf : X.FlatThrough K)
    (ht : 1 ≤ t) (hp : 0 ≤ p) :
    (∫ ω, X.shortfall 0 p ω ∂X.law) ≤ K*(1+p/t)*X.envelope 0 (1/8) t := by
  have ht' := zero_lt_one.trans_le ht
  let f := fun s => ∫ ω, X.shortfall 0 s ω ∂X.law
  let B := K*X.envelope 0 (1/8) t
  have hf' (r) (hr : r ∈ Icc 0 t) : f r ≤ B := (hf t ht r hr).2.1
  have hb := hf' t ⟨ht'.le,le_rfl⟩
  have hb' : 0 ≤ B := le_trans (integral_nonneg fun _ => le_max_right _ _) hb
  obtain ⟨n,r,hr,hr',he,hn⟩ := ratio_remainder ht' hp
  have hcost (j : ℕ) : f (j*t+r) ≤ (1+(j:ℝ))*B := by
    induction j with
    | zero => simpa using hf' r ⟨hr,hr'⟩
    | succ j ih =>
      rw [Nat.cast_succ,show ((j:ℝ)+1)*t+r = t+(j*t+r) by ring]
      refine (flat_shortfall_add h hk ht'.le (by positivity)).trans
        ((add_le_add hb ih).trans_eq ?_)
      ring
  calc
    _ = f (n*t+r) := congrArg f he
    _ ≤ (1+(n:ℝ))*B := hcost n
    _ ≤ (1+p/t)*B := mul_le_mul_of_nonneg_right (by gcongr) hb'
    _ = _ := by unfold B; ring

end Diagram

end TetrominoDeposition.Ages
