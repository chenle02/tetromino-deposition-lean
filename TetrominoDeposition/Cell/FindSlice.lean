/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.OneOccurrence
public import TetrominoDeposition.Cell.ShelteredRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {r m i : ℕ} {y j : ℤ} {u b : ℝ}

lemma find_slice (hT : 2 ≤ T) (hn : regular n) (B : Bits)
    (hw : smallWindows n T r m)
    (hg : nearChange y u r (keepOrdinary (supplied d L n B T))) :
    ∃ i : Fin ⌈(T:ℝ)⌉₊, inSlice d L y u m T n B i := by
  obtain ⟨A,z,D,h,hg,hz⟩ := hg
  let K := runSize d L n B ∘ sliceEnd T
  have h₀ : K 0 = 0 := by simp [K,slice_zero,runSize_zero]
  have h₁ : D.length < K ⌈(T:ℝ)⌉₊ := by
    simp only [K,comp_apply,slice_last hT,runSize,sliceWord,split_at_zero hn]
    change D.length < (keepOrdinary (supplied d L n B T)).length
    rw [h,List.length_append,List.length_cons]
    omega
  obtain ⟨i,hi,hl,hr⟩ := bin_exists h₀ h₁
  obtain ⟨hs,ht,_⟩ := slice_bounds hT hi
  have H := h
  rw [slice_append hn B d L hs ht,keep_add,keep_add] at H
  rw [show K (i+1) = runSize d L n B (sliceEnd T (i+1)) from rfl,
    runSize_extend hn B d L hs] at hr
  obtain ⟨F,G,hx,rfl,rfl⟩ := window_focus H hl hr
  have hc := (hw i hi z.1 hz).component (site_bound hn B d L hs)
  exact ⟨⟨i,hi⟩,F,z,G,hx,hg,hc⟩

end Competition

end TetrominoDeposition.Cell
