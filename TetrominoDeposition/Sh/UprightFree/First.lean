/-
Le Chen. I11b. Charge the first successful time in a finite family, then pass to the
countable union. Book, Chapter 20.
-/
module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Logic.Equiv.List

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.A2

/-- Use only the tests strictly earlier in each finite family. The
countable order itself need not have a least successful index. -/
lemma first_bound {ι Ω : Type*} [LinearOrder ι] [Countable ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E F : ι → Set Ω} {A : Set Ω}
    (hm : ∀ i, MeasurableSet (E i)) (hf : ∀ i, MeasurableSet (F i))
    (hint : ∀ (i : ι) (J : Finset ι), (∀ j ∈ J, j < i) →
      P (E i \ ⋃ j ∈ J, E j) ≤ 2 * P ((E i \ ⋃ j ∈ J, E j) ∩ F i))
    (hs : ∀ i, E i ∩ F i ≤ᵐ[P] A) :
    P (⋃ i, E i) ≤ 2 * P A := by
  classical
  let U := fun J : Finset ι => ⋃ j ∈ J, E j
  have hU : Monotone U := by
    intro J K hJK ω hω
    obtain ⟨j,hj,he⟩ := mem_iUnion₂.mp hω
    exact mem_iUnion₂.mpr ⟨j,hJK hj,he⟩
  have hsub : (⋃ i, E i) ⊆ ⋃ J : Finset ι, U J := by
    intro ω hω
    obtain ⟨i,hi⟩ := mem_iUnion.mp hω
    exact mem_iUnion.mpr ⟨{i},mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self i,hi⟩⟩
  refine (measure_mono hsub).trans ?_
  rw [hU.measure_iUnion]
  refine iSup_le fun J => ?_
  let past := fun i => J.filter (fun j => j < i)
  let G := fun i => E i \ U (past i)
  let B := fun i => G i ∩ F i
  have cover : U J ⊆ ⋃ i ∈ J, G i := by
    intro ω hω
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp hω
    have ht : {j | j ∈ J ∧ ω ∈ E j}.Finite :=
      J.finite_toSet.subset fun _ h => h.1
    obtain ⟨k,⟨hk,hk'⟩,hmin⟩ := Set.exists_min_image _ id ht ⟨i,hi,he⟩
    refine mem_iUnion₂.mpr ⟨k,hk,hk',?_⟩
    intro hu
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hu
    obtain ⟨hj₀,hjk⟩ := Finset.mem_filter.mp hj
    exact hjk.not_ge (hmin j ⟨hj₀,hj'⟩)
  have dis {i j : ι} (hi : i ∈ J) (hij : i < j) : Disjoint (B i) (B j) := by
    refine Set.disjoint_left.mpr fun ω h₁ h₂ => ?_
    exact h₂.1.2 (mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hij⟩,h₁.1.1⟩)
  have hd : (J : Set ι).PairwiseDisjoint B := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact dis hi hij
    · exact (dis hj hji).symm
  have mb (i : ι) : MeasurableSet (B i) :=
    ((hm i).diff ((past i).measurableSet_biUnion fun j _ => hm j)).inter (hf i)
  have hb : (⋃ i ∈ J, B i) ≤ᵐ[P] A := by
    have hall : ∀ᵐ ω ∂P, ∀ i, ω ∈ E i ∩ F i → ω ∈ A := ae_all_iff.mpr hs
    filter_upwards [hall] with ω hω hw
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hw
    exact hω i ⟨hi.1.1,hi.2⟩
  calc
    P (U J) ≤ P (⋃ i ∈ J, G i) := measure_mono cover
    _ ≤ ∑ i ∈ J, P (G i) := measure_biUnion_finset_le J G
    _ ≤ ∑ i ∈ J, 2 * P (B i) := Finset.sum_le_sum fun i _ =>
      hint i (past i) fun _ hj => (Finset.mem_filter.mp hj).2
    _ = 2 * P (⋃ i ∈ J, B i) := by
      rw [← Finset.mul_sum,measure_biUnion_finset hd fun i _ => mb i]
    _ ≤ 2 * P A := mul_le_mul_right (measure_mono_ae hb) _

end TetrominoDeposition.Sh.Upright.A2
