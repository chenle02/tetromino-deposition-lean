/-
Le Chen. Read a finite weighted list at a common real offset. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.PackIndex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open MeasureTheory

namespace Pack

variable {ι α : Type} [Fintype ι] [LinearOrder α] {m : ι → ℝ}

lemma lottery (hm : ∀ i, 0 ≤ m i) {f : ι → α} (hf : Function.Injective f) (g : ι → ℝ) :
    ∃ F : ℝ → ℝ, Integrable F ∧
      (∫ t in (0:ℝ)..(∑ i, m i), F t) = (∑ i, m i * g i) ∧
      ∀ t ∈ Ioc 0 (∑ i, m i), ∃ i, Rank m f t (f i) ∧ F t = g i := by
  classical
  let J (i) := Ioc (left m f (f i)) (right m f (f i))
  let G (i) := (J i).indicator (fun _ => g i)
  have hi (i) : Integrable (G i) := by
    exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)
  refine ⟨fun t => ∑ i, G i t,integrable_finsetSum _ (fun i _ => hi i),?_,?_⟩
  · have h0 : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => hm i
    rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).intervalIntegrable)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hl : 0 ≤ left m f (f i) := by
      apply Finset.sum_nonneg
      intro j _
      split <;> simp [hm]
    have hu : right m f (f i) ≤ ∑ j, m j := by
      apply Finset.sum_le_sum
      intro j _
      split <;> simp [hm]
    have hs := Ioc_subset_Ioc hl hu
    unfold G J
    rw [intervalIntegral.integral_of_le h0, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr hs,setIntegral_const,Real.volume_real_Ioc,right_eq]
    simp [hf.eq_iff,hm,smul_eq_mul]
  · intro t ht
    obtain ⟨i,hi'⟩ := rank_exists f ht
    refine ⟨i,hi',?_⟩
    change (∑ j, G j t) = g i
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact indicator_of_mem (show t ∈ J i from hi') _
    · exact fun j _ hj => indicator_of_notMem
        (show t ∉ J j from fun h => hj (hf (Rank.unique hm h hi'))) _

end Pack

end TetrominoDeposition.Shells.Interior
