module

public import TetrominoDeposition.Cell.GridRegions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Classical

variable {t : ℕ → Time} {A : Tag → Set Time}

def readBin (y : bins t A → ℕ) (z : Tag × ℕ) :=
  if hz : z ∈ bins t A then y ⟨z,hz⟩ else 0

lemma readBin_meas (z : Tag × ℕ) : Measurable (fun y : bins t A → ℕ => readBin y z) := by
  unfold readBin
  split
  · exact measurable_pi_apply _
  · exact measurable_const

lemma readBin_eq (ht : Monotone t) (x : ClockField) (p : Tag) {k : ℕ}
    (h : Ioc (t k) (t (k+1)) ⊆ A p) :
    readBin (fun z : bins t A => onGrid t x z.val) (p,k) = increments t (x p) k := by
  rcases (ht (Nat.le_succ k)).eq_or_lt with he|hl
  · have hn : (p,k) ∉ bins t A := fun hz => hz.1.ne he
    simp [readBin,hn,increments,he]
  · exact dite_eq_left (show (p,k) ∈ bins t A from ⟨hl,h⟩)

lemma sum_bins (h₀ : t 0 = 0) (ht : Monotone t) {x : Time → ℕ}
    (hx : x 0 = 0) (hm : Monotone x) {l r : ℕ} (hlr : l ≤ r) :
    ∑ k ∈ Finset.Ico l r, increments t x k = x (t r) - x (t l) := by
  have h := Finset.sum_range_add_sum_Ico (increments t x) hlr
  change reconstruct (increments t x) l + _ = reconstruct (increments t x) r at h
  rw [reconstruct_eq h₀ ht hx hm, reconstruct_eq h₀ ht hx hm] at h
  exact (Nat.add_sub_cancel_left _ _).symm.trans (by rw [h])

def readRegion (idx : Time → ℕ) (y : bins t A → ℕ) (o : Observation) :=
  let (p,s,u) := o
  if s ≤ u ∧ Ioc s u ⊆ A p then
    ∑ k ∈ Finset.Ico (idx s) (idx u), readBin y (p,k)
  else 0

lemma readRegion_meas (idx : Time → ℕ) (o : Observation) :
    Measurable (fun y : bins t A → ℕ => readRegion idx y o) := by
  rcases o with ⟨p,s,u⟩
  simp only [readRegion]
  split
  · exact Finset.measurable_fun_sum _ fun _ _ => readBin_meas _
  · exact measurable_const

end TetrominoDeposition.Cell
