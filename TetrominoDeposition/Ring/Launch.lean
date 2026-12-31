module

public import TetrominoDeposition.Ring.ModelTarget
public import TetrominoDeposition.Cell.RealRow
public import TetrominoDeposition.Cell.Rule
public import TetrominoDeposition.Landing.Geometry

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {a : Letter L} {j : ℤ}

lemma on_foot (ha : Landing.width a.2 < L) (hj : j ∈ footprint a.2)
    (h : Surface L) :
    launch h a (a.1 + j) = Cell.realStep a.2 j (fun c => h (a.1 + c)) := by
  unfold launch
  refine Graphical.pick_eq _ _ (i := j) ⟨⟨hj,rfl⟩,?_⟩
  exact fun _ hk => Landing.ring_separate a.1 ha hk.1 hj hk.2

lemma off_foot (a : Letter L) (h : Surface L) (x : ZMod L)
    (hx : ∀ j ∈ footprint a.2, a.1 + j ≠ x) : launch h a x = h x := by
  unfold launch
  exact Graphical.pick_default _ _ fun j hj => hx j hj.1 hj.2

lemma physical_row (a : Letter L) (ha : Landing.width a.2 < L)
    (h : ZMod L → ℕ) (j : ℤ) (hj : j ∈ footprint a.2) :
    launch (fun x => h x) a (a.1+j) = raise a.2 j (fun c => h (a.1+c)) := by
  rw [on_foot ha hj]
  obtain ⟨⟨c,hc,he⟩,hm⟩ := Cell.real_row hj (fun c => (h (a.1+c) : ℝ))
  obtain ⟨⟨d,hd,hf⟩,hb⟩ := raise_max a.2 j (fun c => h (a.1+c))
  apply le_antisymm
  · rw [← he]
    simp only
    exact_mod_cast hb c hc
  · refine le_trans ?_ (hm (mem_image_of_mem _ hd))
    exact_mod_cast hf.le

lemma cell_width (e : Bool) : Landing.width (Cell.cell e) = 1 := by
  cases e <;> decide

lemma cell_admissible (hL : 3 ≤ L) (α : unitInterval) : Admissible L (Cell.cellLaw α) := by
  refine ⟨hL, fun g hg => ?_⟩
  by_cases ht : g = Cell.cell true
  · rw [ht, cell_width]; omega
  by_cases hf : g = Cell.cell false
  · rw [hf, cell_width]; omega
  exfalso
  apply hg
  simp [Cell.cellLaw, bernoulliMeasure, Ne.symm ht, Ne.symm hf]

lemma single_cell (hL : 3 ≤ L) (e : Bool) (a : ZMod L) (h : Surface L) :
    launch h (a,Cell.cell e) a =
      if e then max (h a + 1) (max (h (a-1)) (h (a+1))) else h a + 1 := by
  obtain ⟨hf,hr,hw⟩ := Cell.cell_data e
  have hj : (0:ℤ) ∈ footprint (Cell.cell e) := by simp [hf]
  have he := on_foot (a := (a, Cell.cell e)) (by simp [cell_width]; omega) hj h
  simp only [Int.cast_zero, add_zero] at he
  rw [he]
  obtain ⟨⟨c,hc,eq⟩,hm⟩ := Cell.real_row hj (fun c => h (a+c))
  have hb (d : ℤ) (hd : d ∈ readers (Cell.cell e)) :=
    hm (mem_image_of_mem (fun i : ℤ => h (a+i) + (weight (Cell.cell e) 0 i : ℝ)) hd)
  simp only [hw c hc] at eq
  apply le_antisymm
  · rw [← eq]
    cases e <;> simp [hr] at hc
    · subst c; simp
    · rcases hc with rfl|rfl|rfl <;> simp [sub_eq_add_neg]
  · have h₀ := hb 0 (step_bounds _ _ hj).1
    rw [hw 0 (step_bounds _ _ hj).1] at h₀
    cases e
    · simpa using h₀
    · have hl := hb (-1) (by simp [hr])
      have hu := hb 1 (by simp [hr])
      rw [hw (-1) (by simp [hr])] at hl
      rw [hw 1 (by simp [hr])] at hu
      simp only [ite_true]
      exact max_le (by simpa using h₀) (max_le
        (by simpa [sub_eq_add_neg] using hl) (by simpa using hu))

end TetrominoDeposition.Ring
