/-
Le Chen. Two prefix cuts exchange a strip on the complement of its occupied sites. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchChain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Time)

variable {a L : ℝ}

def patchEdge (a L : ℝ) (F : Finset ℤ) (k : ℕ) : PatchCut :=
  fun i => if i ∈ F then 0 else (a+(k:ℝ)*L).toNNReal

lemma patch_time_mono (a : ℝ) (hL : 0 ≤ L) : Monotone (fun k : ℕ => a+(k:ℝ)*L) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hL) _

lemma patchEdge_le (ha : 0 ≤ a) (hL : 0 ≤ L) {F : Finset ℤ} {i : ℤ} (hi : i ∉ F)
    (t : Time) (k : ℕ) : t ≤ patchEdge a L F k i ↔ (t:ℝ) ≤ a+(k:ℝ)*L := by
  rw [← NNReal.coe_le_coe,patchEdge,ite_eq_right hi,
    Real.coe_toNNReal _ (add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hL))]

open scoped Classical in
lemma patch_step (ha : 0 ≤ a) (hL : 0 ≤ L) (F : Finset ℤ) (t : Time) (i : ℤ)
    (k : ℕ) (bs : List PatchCut) :
    patchFlip t i (patchEdge a L F k :: patchEdge a L F (k+1) :: bs) ↔
      if (t:ℝ) ∈ Ioc (a+(k:ℝ)*L) (a+((k+1:ℕ):ℝ)*L) ∧ i ∉ F
      then ¬ patchFlip t i bs else patchFlip t i bs := by
  rw [patchFlip,patchFlip]
  by_cases hi : i ∈ F
  · by_cases ht : t ≤ 0 <;> simp [patchEdge,hi,ht]
  have he := patchEdge_le ha hL hi t
  by_cases h : (t:ℝ) ≤ a+(k:ℝ)*L
  · have h' := h.trans (patch_time_mono a hL k.le_succ)
    simp [hi,(he _).mpr h,(he _).mpr h',h.not_gt]
  by_cases h' : (t:ℝ) ≤ a+((k+1:ℕ):ℝ)*L
  · rw [ite_eq_right (mt (he k).mp h),ite_eq_left ((he _).mpr h'),
      ite_eq_left (show (t:ℝ) ∈ Ioc (a+(k:ℝ)*L) (a+((k+1:ℕ):ℝ)*L) ∧ i ∉ F from
        ⟨⟨lt_of_not_ge h,h'⟩,hi⟩)]
  rw [ite_eq_right (mt (he k).mp h),ite_eq_right (mt (he (k+1)).mp h'),
    ite_eq_right (show ¬((t:ℝ) ∈ Ioc (a+(k:ℝ)*L) (a+((k+1:ℕ):ℝ)*L) ∧ i ∉ F) from
      fun hh => h' hh.1.2)]

end TetrominoDeposition.Shells.Selected
