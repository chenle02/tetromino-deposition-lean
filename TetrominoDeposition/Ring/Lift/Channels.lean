/-
Le Chen. Place each physical mark on the active channel and use disjoint unused rows. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Record
public import TetrominoDeposition.Ring.SplitRanks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {M : ℕ} [NeZero M]

def rowIndex (e : Bool) (j : Sources M × ℕ) : ℤ × ℕ :=
  (if j.1.2 = e then (j.1.1.val : ℤ) else -(j.1.1.val : ℤ) - 1, j.2)

lemma row_injective (e : Bool) : Injective (rowIndex (M:=M) e) := by
  rintro ⟨⟨i,u⟩,k⟩ ⟨⟨j,v⟩,m⟩ h
  suffices i.val = j.val ∧ u = v ∧ k = m by
    simp [ZMod.val_injective M this.1,this.2.1,this.2.2]
  cases e <;> cases u <;> cases v <;> simp [rowIndex,-ZMod.natCast_val] at h ⊢ <;> omega

def rowsFor (M : ℕ) (e : Bool) (b : Cell.Bits) : JarRows M :=
  Cell.marks b ∘ rowIndex e

def channelProb (e : Bool) : unitInterval := if e then 1 else 0

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Cell.Bits} {α : unitInterval}

lemma endpoint_inputs (M : ℕ) [NeZero M] (e : Bool) (h : MarkedClocks α P N B) :
    SplitInputs (channelProb e) (Cell.cellLaw α) P N (fun _ _ => e) (rowsFor M e ∘ B) := by
  have hc : MarkedClocks (channelProb e) P N (fun _ _ => e) := by
    refine ⟨h.1,measurable_const,indepFun_const_right _ _,
      h.2.2.2.1.comp (fun _ _ => e) (fun _ => measurable_const),?_⟩
    intro j
    refine ⟨aemeasurable_const,?_⟩
    cases e <;> simp [Measure.map_const,channelProb,bernoulliMeasure_zero,bernoulliMeasure_one]
  have hh := Cell.cell_inputs h
  have m : Measurable (fun b : Marks => b ∘ rowIndex (M:=M) e) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  exact ⟨hc,m.comp hh.2.1,hh.2.2.2.1.precomp (row_injective e),fun j => hh.2.2.2.2 (rowIndex e j),
    hh.2.2.1.comp (measurable_id.prodMk measurable_const) m⟩

lemma cell_support (α : unitInterval) (a : Mark) (ha : Cell.cellLaw α {a} ≠ 0) : isCell a := by
  by_cases ht : Cell.cell true ∈ ({a} : Set Mark)
  · exact ⟨true,(mem_singleton_iff.mp ht).symm⟩
  by_cases hf : Cell.cell false ∈ ({a} : Set Mark)
  · exact ⟨false,(mem_singleton_iff.mp hf).symm⟩
  exact (ha (bernoulliMeasure_apply_of_notMem_of_notMem α (measurableSet_singleton a) ht hf)).elim

lemma fixed_choices (e : Bool) (n : Counts) (b : Cell.Bits) (k : ℕ) :
    choices n (fun _ => e) (rowsFor M e b) k =
      (((letter M n b k).1,e),(letter M n b k).2) := by
  simp [choices,readRow,colourRanks,rowsFor,rowIndex,Cell.marks,letter,earlier,-ZMod.natCast_val,
    (ZMod.val_injective M).eq_iff]

end TetrominoDeposition.Ring.Lift
