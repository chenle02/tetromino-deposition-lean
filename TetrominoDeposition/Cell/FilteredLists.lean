/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SplitWeight

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {K : Ω → Time → ℕ} {X : Ω → ℕ → Label L} {U V W A D Y : List (Label L)}
  {p : ZMod L → Bool} {i : ZMod L} {C : Set Ω} {h : Time} {c : ℝ}

variable {F : Ω → List (Label L)} {f : Label L → Bool}

omit [NeZero L] in
lemma filtered_lists (hc : MeasurableSet C)
    (hm : ∀ w, MeasurableSet {ω | F ω = w})
    (ha : ∀ z ∈ A, f z = true) (hd : ∀ z ∈ D, f z = false)
    (mass : ∀ U, U.filter f = A → U.filter (fun z => !(f z)) = D →
      P.real {ω | ω ∈ C ∧ F ω = U} = c * listFactor α h U) :
    P.real {ω | ω ∈ C ∧ (F ω).filter f = A ∧ (F ω).filter (fun z => !(f z)) = D} =
      c * listFactor α h A * listFactor α h D := by
  classical
  let E := fun U => {ω | ω ∈ C ∧ F ω = U}
  have eq : {ω | ω ∈ C ∧ (F ω).filter f = A ∧ (F ω).filter (fun z => !(f z)) = D} =
      ⋃ U ∈ merges A D, E U := by
    ext ω
    simp only [mem_iUnion]
    constructor
    · rintro ⟨hw,he,hg⟩
      exact ⟨F ω,by rw [← he,← hg]; exact split_merged _ _,hw,rfl⟩
    · rintro ⟨U,hU,hw,hf⟩
      rw [← hf] at hU
      exact ⟨hw,merged_split ha hd hU⟩
  have hh : (merges A D : Set (List (Label L))).PairwiseDisjoint E := by
    intro U _ V _ hne
    exact Set.disjoint_left.mpr fun _ hu hv => hne (hu.2.symm.trans hv.2)
  have hn : ((merges A D).card:ℝ) ≠ 0 := by
    rw [count_merges ha hd]
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  rw [eq,measureReal_biUnion_finset hh (fun w _ => hc.inter (hm w))]
  have hs : ∀ w ∈ merges A D, P.real (E w) =
      c * listFactor α h A * listFactor α h D / (merges A D).card := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := merged_split ha hd hw
    rw [eq_div_iff hn,count_merges ha hd]
    unfold E
    rw [mass w h₁ h₂,mul_assoc,mul_comm (listFactor α h w),split_factor f h₁ h₂,mul_assoc]
  rw [Finset.sum_congr rfl hs,Finset.sum_const,nsmul_eq_mul]
  field_simp

end Competition

end TetrominoDeposition.Cell
