/-
Le Chen. Tiling the final interval by an integer number of pieces. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.LastTail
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

variable {u r l ξ D p k K A B z : ℝ}

lemma last_stretch (h : LineInput.{v}) (hk : X.KernelInput) (hl : 0 < l)
    (hD : 0 < D) (hA : 1 ≤ A) {n : ℕ} (hn : 1 ≤ n) (hp : 0 ≤ p)
    (ht : X.FullTail u (p/n) l ξ (A*D) (X.speed u)) :
    X.LastTail u p l (ξ*p) D A (2*chainCost^n) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : (n:ℝ)*(p/n) = p := mul_div_cancel₀ _ hn'.ne'
  intro a ha z _ F hF
  have hF' := fun i hi j hj => (hF i hi j hj).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hD.le hA) hl.le)
  simpa only [he] using full_stretch h hk ht (div_nonneg hp hn'.le) hl
    (mul_pos (zero_lt_one.trans_le hA) hD) n ha z F hF'

lemma last_pieces (hc : 0 < k) (hK : 0 < K) (hB : 0 < B) :
    ∃ A L : ℝ, 1 ≤ A ∧ 0 < L ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {u r l D ξ p : ℝ}, LineInput.{v} → X.KernelInput → X.Tails k K u r l D ξ →
      0 ≤ r → 0 < l → 0 < D → 0 ≤ p → p ≤ B*r →
      X.LastTail u p l (ξ*p) D A L := by
  obtain ⟨n,hn⟩ := exists_nat_ge B
  have hn' := hB.trans_le hn
  obtain ⟨N,hN,hf⟩ := spread_full.{v} hc hK
  refine ⟨N,2*chainCost^n,by exact_mod_cast hN,mul_pos zero_lt_two (pow_pos chainCost_pos _),?_⟩
  intro Ω _ X u r l D ξ p h hk ht hr hl hD hp hp'
  refine last_stretch h hk hl hD (by exact_mod_cast hN) (Nat.cast_pos.mp hn') hp ?_
  exact hf hk ht hr hl hD ⟨div_nonneg hp hn'.le,
    (div_le_iff₀' hn').mpr (hp'.trans (mul_le_mul_of_nonneg_right hn hr))⟩

end Diagram

end TetrominoDeposition.Ages
