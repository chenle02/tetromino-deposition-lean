/-
Le Chen. Variation of two maxima when one start nearly wins at both ends. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.VariationKernel
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

namespace TetrominoDeposition.Ages

variable {ι : Type*} [LinearOrder ι] {Q : ι → ℕ → ℝ → Prop} {x : ι}
  {f : ι → ℝ} {F S q : ℕ → ℝ} {N : ℕ} {d : ℝ}

/-- A single start within d of both endpoint maxima for F controls the
variation of S-F. The second input f can be arbitrary. The existential
conditions also handle missing pairs and ties among maximizers. -/
theorem common_start_variation (h : OrderedKernel Q)
    (hF : OutputOn Q (fun _ => 0) F N) (hS : OutputOn Q f S N)
    (h₀ : ∃ p, Q x 0 p ∧ F 0-p ≤ d) (hN : ∃ p, Q x N p ∧ F N-p ≤ d) :
    (∑ i ∈ Finset.range N, |(S (i+1)-F (i+1))-(S i-F i)|) ≤
      (S 0-F 0)+(S N-F N)-2*f x+4*d := by
  obtain ⟨a,ha,ha'⟩ := h₀
  obtain ⟨b,hb,hb'⟩ := hN
  obtain ⟨q,hq⟩ := h.between hF ha hb
  rw [h.unique ha (hq 0 (Nat.zero_le _))] at ha'
  rw [h.unique hb (hq N le_rfl)] at hb'
  have h₁ := h.valley hF hq
  have h₂ := h.valley hS hq
  refine le_trans ?_ ((add_le_add h₂ h₁).trans (by linarith only [ha',hb']))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show S (i+1)-F (i+1)-(S i-F i) =
    (S (i+1)-q (i+1)-(S i-q i)) - (F (i+1)-q (i+1)-(F i-q i)) by ring]
  exact abs_sub _ _

end TetrominoDeposition.Ages
