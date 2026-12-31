/-
Le Chen. Transferring a selected passage test from its relative record. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ReadScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

open Cell

variable {a p : ℝ}

def shiftedRecord (X : Diagram Ω) (a p : ℝ) (y : ℤ) (ω : Ω) (b : Tag) :=
  X.piece a p ω (b.1+y,b.2)

lemma paired_test (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u : ℝ) (x : ClockField → ℤ) (hx : Measurable x) (y : ℤ) (P : ℝ → Prop) :
    ∃ U : Set ClockField, MeasurableSet U ∧
      {ω | ∃ b, X.HasScore a p u (x (X.shiftedRecord a p y ω)+y) y ω b ∧ P b} =ᵐ[X.law]
        X.shiftedRecord a p y ⁻¹' U ∧
      {ω | ∃ b, X.HasScore 0 p u (x (X.shiftedRecord 0 p 0 ω)) 0 ω b ∧ P b} =ᵐ[X.law]
        X.shiftedRecord 0 p 0 ⁻¹' U := by
  obtain ⟨R,hm,hr⟩ := hk.2.2.1 p hp
  let U := {g : ClockField | ∃ i k : ℤ, x g = i ∧ R g i 0 k ∧
    P (X.d*k - X.drift*p + u*(i:ℝ))}
  have hU : MeasurableSet U := by
    simp only [U,ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k =>
      (hx (measurableSet_singleton i)).inter ((hm i 0 k).inter (MeasurableSet.const _))
  have he (t : ℝ) (ht : 0 ≤ t) (z : ℤ) :
      {ω | ∃ b, X.HasScore t p u (x (X.shiftedRecord t p z ω)+z) z ω b ∧ P b} =ᵐ[X.law]
        X.shiftedRecord t p z ⁻¹' U := by
    filter_upwards [hr t ht z] with ω hω
    have hz (i k : ℤ) : R (X.shiftedRecord t p z ω) i 0 k ↔
        X.slabWeight t p (i+z) z ω = ↑k := by
      simpa only [zero_add] using! hω i 0 k
    simp only [U,mem_preimage,mem_ofPred_eq,hz,HasScore,slabWeight,Int.cast_add,add_sub_cancel_right]
    constructor
    · rintro ⟨_,⟨k,hk',rfl⟩,hb⟩
      exact ⟨_,k,rfl,hk',hb⟩
    rintro ⟨i,k,rfl,hk',hb⟩
    exact ⟨_,⟨k,hk',rfl⟩,hb⟩
  exact ⟨U,hU,he a ha y,by simpa only [add_zero] using he 0 le_rfl 0⟩

lemma initial_record (hk : X.KernelInput) (p : ℝ) :
    X.shiftedRecord 0 p 0 =ᵐ[X.law] X.record p := by
  filter_upwards [hk.1] with ω hω
  funext i t
  have ht : X.physical 0 = 0 := by simp [physical]
  have hz : Cell.fieldOf (X.N ω) (X.B ω) i 0 = 0 :=
    (((Cell.decomposition _ hω.1.1 (X.B ω)).2 i.2).1 i.1).1
  simp only [shiftedRecord,add_zero,Prod.mk.eta,piece,record,through,restart,ht,zero_add,hz,
    Nat.sub_zero]

lemma slab_select_law (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u : ℝ) (x : ClockField → ℤ) (hx : Measurable x) (y : ℤ) (P : ℝ → Prop) :
    X.law.real {ω | ∃ b, X.HasScore a p u (x (X.shiftedRecord a p y ω)+y) y ω b ∧ P b} =
      X.law.real {ω | ∃ b, X.HasScore 0 p u (x (X.record p ω)) 0 ω b ∧ P b} := by
  obtain ⟨U,hm,hr,hr'⟩ := paired_test hk ha hp u x hx y P
  have he : {ω | ∃ b, X.HasScore 0 p u (x (X.record p ω)) 0 ω b ∧ P b} =ᵐ[X.law]
      X.shiftedRecord 0 p 0 ⁻¹' U := by
    refine EventuallyEqSet.trans ?_ hr'
    filter_upwards [initial_record hk p] with ω hω
    simp only [hω]
  have hd := (hk.2.1 a ha p hp y).trans (hk.2.1 0 le_rfl p hp 0).symm
  unfold Measure.real
  rw [measure_congr hr,measure_congr he]
  exact congrArg ENNReal.toReal (hd.measure_mem_eq hm)

lemma slab_test_law (hk : X.KernelInput) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (u : ℝ) (x y : ℤ) (P : ℝ → Prop) :
    X.law.real {ω | ∃ b, X.HasScore a p u (x+y) y ω b ∧ P b} =
      X.law.real {ω | ∃ b, X.HasScore 0 p u x 0 ω b ∧ P b} :=
  slab_select_law hk ha hp u (fun _ => x) measurable_const y P

end Diagram

end TetrominoDeposition.Ages
