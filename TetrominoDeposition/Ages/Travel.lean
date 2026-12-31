/-
Le Chen. Joint thresholds on a displacement and its score at a fixed output. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SlabLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u a r k K D w σ t L m A B : ℝ} {i j : ℤ}

/-- Existence of a path meeting both a signed displacement and a score threshold. -/
def travel (X : Diagram Ω) (a r u σ A B : ℝ) (i : ℤ) : Set Ω :=
  {ω | ∃ x : ℤ, ∃ q : ℝ, X.HasScore a r u x i ω q ∧ A ≤ σ*((x:ℝ)-i) ∧ r*X.speed u-B ≤ q}

lemma Sees.travel (hk : X.KernelInput) {Y : Ω → Cell.ClockField}
    (hh : X.Sees Y a r) (ha : 0 ≤ a) (hr : 0 ≤ r) (u σ A B : ℝ) (i : ℤ) :
    X.Reads Y (X.travel a r u σ A B i) := by
  unfold Diagram.travel
  refine reads_exists fun x => ?_
  exact hh.test hk ha hr u x i (fun q => A ≤ σ*((x:ℝ)-i) ∧ r*X.speed u-B ≤ q)

lemma travel_event (hk : X.KernelInput) (ha : 0 ≤ a) (hr : 0 ≤ r) (u σ A B : ℝ) :
    ∃ U : Set Cell.ClockField, MeasurableSet U ∧ ∀ i : ℤ,
      X.travel a r u σ A B i =ᵐ[X.law] X.shiftedRecord a r i ⁻¹' U := by
  obtain ⟨R,hR,hv⟩ := hk.2.2.1 r hr
  let U := {f : Cell.ClockField | ∃ x n : ℤ, R f x 0 n ∧ A ≤ σ*x ∧
    r*X.speed u-B ≤ X.d*n-X.drift*r+u*x}
  refine ⟨U,?_,fun i => ?_⟩
  · simp only [U,ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun n =>
      (hR x 0 n).inter ((MeasurableSet.const _).inter (MeasurableSet.const _))
  filter_upwards [hv a ha i] with ω hω
  have hh (x n : ℤ) : R (X.shiftedRecord a r i ω) x 0 n ↔
      X.slabWeight a r (x+i) i ω = ↑n := by simpa only [zero_add] using! hω x 0 n
  simp only [travel,U,mem_preimage,mem_ofPred_eq,hh,HasScore,slabWeight]
  constructor
  · rintro ⟨x,_,⟨n,hn,rfl⟩,ha',hb⟩
    exact ⟨x-i,n,by rwa [sub_add_cancel],by rwa [Int.cast_sub],by rwa [Int.cast_sub]⟩
  rintro ⟨x,n,hn,ha',hb⟩
  exact ⟨x+i,_,⟨n,hn,rfl⟩,by rwa [Int.cast_add,add_sub_cancel_right],
    by rwa [Int.cast_add,add_sub_cancel_right]⟩

lemma travel_law (hk : X.KernelInput) (ha : 0 ≤ a) (hr : 0 ≤ r) (u σ A B : ℝ) (i : ℤ) :
    X.law.real (X.travel a r u σ A B i)ᶜ = X.law.real (X.travel a r u σ A B 0)ᶜ := by
  obtain ⟨U,hm,he⟩ := travel_event hk ha hr u σ A B
  rw [measureReal_def,measureReal_def,measure_congr (he i).compl,measure_congr (he 0).compl]
  exact congrArg ENNReal.toReal (((hk.2.1 a ha r hr i).trans
    (hk.2.1 a ha r hr 0).symm).measure_mem_eq hm.compl)

end Diagram

end TetrominoDeposition.Ages
