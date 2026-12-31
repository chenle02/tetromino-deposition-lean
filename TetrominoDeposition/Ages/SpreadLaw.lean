/-
Le Chen. A common deterministic time shift for all passage tests in a slab. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SlabLaw

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {a b p : ℝ}

/-- One measurable event on the common record, with the duration fixed. -/
lemma spread_law (hk : X.KernelInput) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (u : ℝ) (F : Finset ℤ) (P : ℤ → ℤ → ℝ → Prop) :
    X.law.real {ω | ∃ y ∈ F, ∃ x q, X.HasScore a p u x y ω q ∧ P x y q} =
    X.law.real {ω | ∃ y ∈ F, ∃ x q, X.HasScore b p u x y ω q ∧ P x y q} := by
  obtain ⟨R,hm,hr⟩ := hk.2.2.1 p hp
  let U := {g : ClockField | ∃ y ∈ F, ∃ x k : ℤ, R g x y k ∧
    P x y (X.d*k - X.drift*p + u*((x:ℝ)-y))}
  have hU : MeasurableSet U := by
    simp only [U,ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun y => (MeasurableSet.const _).inter
      (MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun k =>
        (hm x y k).inter (MeasurableSet.const _))
  have he (t : ℝ) (ht : 0 ≤ t) :
      {ω | ∃ y ∈ F, ∃ x q, X.HasScore t p u x y ω q ∧ P x y q} =ᵐ[X.law]
        X.shiftedRecord t p 0 ⁻¹' U := by
    filter_upwards [hr t ht 0] with ω hω
    have hz (x y k : ℤ) : R (X.shiftedRecord t p 0 ω) x y k ↔
        X.slabWeight t p x y ω = ↑k := by
      have h' : R (X.shiftedRecord t p 0 ω) x y k ↔
          X.slabWeight t p (x+0) (y+0) ω = ↑k := hω x y k
      simpa only [add_zero] using h'
    simp only [U,mem_preimage,mem_ofPred_eq,hz,HasScore,slabWeight]
    constructor
    · rintro ⟨y,hy,x,_,⟨k,hk',rfl⟩,hq⟩
      exact ⟨y,hy,x,k,hk',hq⟩
    rintro ⟨y,hy,x,k,hk',hq⟩
    exact ⟨y,hy,x,_,⟨k,hk',rfl⟩,hq⟩
  have hd := (hk.2.1 a ha p hp 0).trans (hk.2.1 b hb p hp 0).symm
  unfold Measure.real
  rw [measure_congr (he a ha),measure_congr (he b hb)]
  exact congrArg ENNReal.toReal (hd.measure_mem_eq hU)

end TetrominoDeposition.Ages.Diagram
