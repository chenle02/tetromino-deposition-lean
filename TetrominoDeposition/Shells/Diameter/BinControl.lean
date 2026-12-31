/-
Le Chen. The usable panels of a path with bounded total cost. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.BinPath
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

lemma bin_control {m : ℕ} {a t v W B K : ℝ} {X : AxisZ}
    (hW : 0 < W) (hB : 0 < B) (hK : 0 < K)
    {Z : ℕ → ℤ → ℝ} (hZ : ∀ j < m, ∀ i : ℤ, 0 ≤ Z j i ∧
      ∀ p, panel (a+j*t) t X p → (p.start:ℝ) ∈ Ico (i*W) (i*W+W) →
        |(p.displacement:ℝ)|/(2*W) - Z j i ≤ p.cost v/B)
    {p : ℕ → History} (hp : ∀ j < m, panel (a+j*t) t X (p j))
    (hh : ∀ j, j+1 < m → (p j).finish = (p (j+1)).start)
    (hc : (∑ j ∈ Finset.range m, (p j).cost v) ≤ m*B)
    (hs : (∑ j ∈ Finset.range m, Z j (binPath W p j)) ≤
      K*m + (1/8)*∑ j ∈ Finset.range m, |(binPath W p (j+1):ℝ)-binPath W p j|) :
    ∃ J : Finset ℕ, J ⊆ Finset.range m ∧ m ≤ 2*J.card ∧
      ∀ j ∈ J, |((p j).displacement:ℝ)| ≤ 2*(4*K+4)*W ∧
        -(2*(4*K+4)*B) ≤ (p j).cost v := by
  let d (j : ℕ) := |((p j).displacement:ℝ)|/W
  let c (j : ℕ) := (p j).cost v/B
  let e (j : ℕ) := Z j (binPath W p j)
  have hd (j : ℕ) (_ : j < m) : 0 ≤ d j := div_nonneg (abs_nonneg _) hW.le
  have he (j : ℕ) (hj : j < m) : 0 ≤ e j := (hZ j hj _).1
  have hu (j : ℕ) (hj : j < m) : d j/2-e j ≤ c j := by
    unfold d
    rw [← div_mul_eq_div_div,mul_comm W]
    exact (hZ j hj _).2 (p j) (hp j hj) (bin_contains hh hW hj)
  have hcost : (∑ j ∈ Finset.range m, c j) ≤ m := by
    unfold c
    rw [← Finset.sum_div,div_le_iff₀ hB]
    exact hc
  have hsum : (∑ j ∈ Finset.range m, e j) ≤
      K*m + (1/8)*∑ j ∈ Finset.range m, (d j+1) := by
    exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun _ hj => bin_change hh hW (Finset.mem_range.mp hj))) (by positivity)))
  obtain ⟨J,hJ,hcard,hgood⟩ := bin_average hK hd he hu hcost hsum
  refine ⟨J,hJ,hcard,fun j hj => ⟨(div_le_iff₀ hW).mp (hgood j hj).1,?_⟩⟩
  rw [← neg_mul]
  exact (le_div_iff₀ hB).mp (hgood j hj).2

end TetrominoDeposition.Shells.Diameter
