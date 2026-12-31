/-
Le Chen. Finite-box acceleration of marked clocks on the line. Book, Chapter 13. For the
change of experiment and constants.
-/
module

public import TetrominoDeposition.Cell.MaskReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention
open scoped ENNReal

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J : List Slot} {z : Slot} {i : ℤ} {Λ : Finset ℤ}
  {x : TrialField} {α β δ : unitInterval}

def openLabel (u : ℝ) (r T : Time) (p : ParentHistory) (v : Time) (i : ℤ) : ℝ≥0∞ :=
  if readOpenOrigin u r T ((p,v),i) = 0 then 1 else 0

def nearLabels (u : ℝ) (r T : Time) (p : ParentHistory) (v : Time) (i : ℤ) :=
  openLabel u r T p v (i-1) + openLabel u r T p v i + openLabel u r T p v (i+1)

lemma nearLabels_meas (u : ℝ) (r T : Time) (i : ℤ) :
    Measurable fun a : ParentHistory × Time => nearLabels u r T a.1 a.2 i := by
  have hm (j : ℤ) : Measurable fun a : ParentHistory × Time =>
      openLabel u r T a.1 a.2 j :=
    Measurable.ite (measurableSet_eq_fun ((readOpen_meas u r T).comp
      (measurable_id.prodMk measurable_const)) measurable_const) measurable_const measurable_const
  exact ((hm (i-1)).add (hm i)).add (hm (i+1))

lemma eligible_label (hp : good p.1.1) (hv : v ≤ T) {a b : Bool}
    (he : eligible u r v p i a b = true) : 1 ≤ nearLabels u r T p v i := by
  obtain ⟨j,hj,ho⟩ := eligible_near u r v p i a b he
  have hj' : openLabel u r T p v j = 1 := by simp [openLabel,readOpen_eq hp hv,ho]
  rw [abs_le] at hj
  have hh : j = i-1 ∨ j = i ∨ j = i+1 := by omega
  rw [← hj',nearLabels]
  rcases hh with h|h|h <;> rw [h]
  · exact le_add_right (le_add_right le_rfl)
  · exact le_add_right (le_add_left le_rfl)
  · exact le_add_left le_rfl

lemma total_near (u : ℝ) (r T : Time) (p : ParentHistory) (v : Time) :
    (∑' i, nearLabels u r T p v i) = 3 * ∑' i, openLabel u r T p v i := by
  have h (a : ℤ) : (∑' i, openLabel u r T p v (i+a)) = ∑' i, openLabel u r T p v i :=
    (Equiv.addRight a).tsum_eq _
  simp only [nearLabels,sub_eq_add_neg,tsum_add,h]
  rw [show (3:ℝ≥0∞) = 2+1 by norm_num,add_mul,two_mul,one_mul]

end TetrominoDeposition.Cell
