/-
Le Chen. Sum the successive pairing errors over a division. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripDivisionBudget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripDivision

lemma across_fin {j n : ℕ} (f : ℕ → ℕ → ℝ) :
    across j n f = ∑ i : Fin j, ∑ k : Fin n, f i.val k.val := by
  simp only [across,Fin.sum_univ_eq_sum_range]
  exact (Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ Finset.range n, f i k) j).symm

lemma sum_bound {j n K : ℕ} {e u v w : ℕ → ℕ → ℝ}
    {d : Fin j → Fin n → ℤ → ℝ} {a b c r t : ℝ}
    (h₁ : across j n (fun i k => |e i k - u i k|) ≤ a)
    (h₂ : across j n (fun i k => |u i k - v i k|) ≤ b)
    (h₃ : across j n (fun i k => |v i k - w i k|) ≤ c)
    (h₄ : ∀ i : Fin j, ∀ k : Fin n,
      |w i.val k.val - ∑ x ∈ shifts K, d i k x| ≤ r)
    (h₅ : (∑ p ∈ (Finset.univ : Finset (Fin j)) ×ˢ
        ((Finset.univ : Finset (Fin n)) ×ˢ shifts K),
        |d p.1 p.2.1 p.2.2|) ≤ t) :
    across j n e ≤ a+b+c+(j:ℝ)*n*r+t := by
  rw [across_fin] at h₁ h₂ h₃ ⊢
  simp only [Finset.sum_product] at h₅
  have hr : (∑ _i : Fin j, ∑ _k : Fin n, r) = (j:ℝ)*n*r := by
    simp [mul_assoc]
  rw [← hr]
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃)
    le_rfl) h₅)
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
  have h := (le_abs_self _).trans (h₄ i k)
  have hx := (le_abs_self _).trans (Finset.abs_sum_le_sum_abs (d i k) (shifts K))
  linarith only [h,hx,le_abs_self (e i.val k.val-u i.val k.val),
    le_abs_self (u i.val k.val-v i.val k.val),le_abs_self (v i.val k.val-w i.val k.val)]

end StripDivision

end TetrominoDeposition.Cell
