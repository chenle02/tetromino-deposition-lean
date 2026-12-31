/-
Le Chen. T:sh-order, I4a, following SQ1 Q4f. A finite first crossing under independent
cuts. Book, Chapter 20. Adapted from Sh/Scales/PathScan.lean for the upright bar (move reward
3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PartsTarget
public import TetrominoDeposition.Sh.UprightScales.PathJoin
public import TetrominoDeposition.Sh.UprightScales.Ordered

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Test the first active index. At each index an independent bad event has
conditional probability at most b. Only the tests through that index need
to be read by its observation. -/
lemma scan {ι : Type*} [LinearOrder ι] [Fintype ι]
    {Y Z : ι → Type*} [∀ i, MeasurableSpace (Y i)] [∀ i, MeasurableSpace (Z i)]
    (y : ∀ i, Ω → Y i) (z : ∀ i, Ω → Z i)
    (hi : ∀ i, IndepFun (y i) (z i) P)
    (A : ι → Set Ω) (hm : ∀ i, NullMeasurableSet (A i) P)
    (hr : ∀ i j, j ≤ i → ∃ S : Set (Y i), MeasurableSet S ∧ A j = y i ⁻¹' S)
    (E : ∀ i, Set (Z i)) (he : ∀ i, MeasurableSet (E i))
    {b : ℝ} (hb : ∀ i, P.real (z i ⁻¹' E i) ≤ b)
    {D : Set Ω} (hd : ∀ i, ∀ᵐ ω ∂P, ω ∈ A i → ω ∈ D → z i ω ∈ E i) :
    P.real ((⋃ i, A i) ∩ D) ≤ b * P.real (⋃ i, A i) := by
  classical
  let F (i : ι) := A i ∩ (⋃ j : {j // j < i}, A j.val)ᶜ
  have hF (i : ι) : NullMeasurableSet (F i) P :=
    (hm i).inter (NullMeasurableSet.iUnion fun j : {j // j < i} => hm j.val).compl
  have hdis : Pairwise (Disjoint on F) := by
    intro i j h
    apply disjoint_left.mpr
    intro ω hx hy
    rcases lt_or_gt_of_ne h with hlt|hlt
    · exact hy.2 (mem_iUnion.mpr ⟨⟨i,hlt⟩,hx.1⟩)
    · exact hx.2 (mem_iUnion.mpr ⟨⟨j,hlt⟩,hy.1⟩)
  have hcov : (⋃ i, A i) = ⋃ i, F i := by
    ext ω
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i,hi'⟩
      let s := Finset.univ.filter (fun j => ω ∈ A j)
      have hs : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩⟩
      refine ⟨s.min' hs,(Finset.mem_filter.mp (s.min'_mem hs)).2,?_⟩
      intro hu
      obtain ⟨j,hj⟩ := mem_iUnion.mp hu
      exact j.property.not_ge (s.min'_le j.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
    · rintro ⟨i,h⟩
      exact ⟨i,h.1⟩
  have hsum : P.real (⋃ i, F i) = ∑ i, P.real (F i) := by
    simp only [measureReal_def, measure_iUnion₀ (hdis.mono fun _ _ h => h.aedisjoint) hF,
      tsum_fintype, ENNReal.toReal_sum (fun _ _ => measure_ne_top P _)]
  rw [hcov, iUnion_inter, hsum, Finset.mul_sum]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hsub : P.real (F i ∩ D) ≤ P.real (F i ∩ z i ⁻¹' E i) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hd i] with ω h hω using ⟨hω.1,h hω.1.1 hω.2⟩
  have hprod : P.real (F i ∩ z i ⁻¹' E i) = P.real (F i) * P.real (z i ⁻¹' E i) := by
    obtain ⟨S,hS,hA⟩ := hr i i le_rfl
    choose R hR hB using fun j : {j // j < i} => hr i j.val j.property.le
    have hFi : F i = y i ⁻¹' (S ∩ (⋃ j, R j)ᶜ) := by
      simp only [F,hA,preimage_inter,preimage_compl,preimage_iUnion,← hB]
    rw [hFi, measureReal_def, (hi i).measure_inter_preimage_eq_mul _ _
      (hS.inter (MeasurableSet.iUnion hR).compl) (he i), ENNReal.toReal_mul]
    rfl
  rw [hprod,mul_comm] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_right (hb i) measureReal_nonneg)

end TetrominoDeposition.Sh.UprightScales.Path
