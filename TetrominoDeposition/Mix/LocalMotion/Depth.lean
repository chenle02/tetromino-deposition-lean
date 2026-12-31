/-
Le Chen. Motion test: every start of the last r units is near the output.
Book, Chapter 19 (initial depth) and mest 3. The bound at age zero and site zero is
`reach_tail`; the common record moves it to any window and any site.
-/
module

public import TetrominoDeposition.Mix.ScoreEvery
public import TetrominoDeposition.Ages.SlabLaw
public import TetrominoDeposition.Ages.KernelProof
public import TetrominoDeposition.Speed.GradientSubadd

@[expose] public section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.LocalMotion

open Cell Ages Ages.Diagram

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma kernel_input : X.KernelInput :=
  kernelSupply X.α Speed.lineInput S X rfl

/-- The law of the displacements to an output does not depend on the window or on the site. -/
lemma start_law {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (y : ℤ) (A : Set ℤ) :
    X.law.real {ω | ∃ x q, X.HasScore a p 0 x y ω q ∧ x - y ∈ A} =
      X.law.real {ω | ∃ x q, X.HasScore 0 p 0 x 0 ω q ∧ x ∈ A} := by
  have hk := kernel_input X
  obtain ⟨R, hm, hr⟩ := hk.2.2.1 p hp
  let U := {g : ClockField | ∃ x k : ℤ, R g x 0 k ∧ x ∈ A}
  have hU : MeasurableSet U := by
    simp only [U, ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun k =>
      (hm x 0 k).inter (MeasurableSet.const _)
  have he (t : ℝ) (ht : 0 ≤ t) (i : ℤ) :
      {ω | ∃ x q, X.HasScore t p 0 x i ω q ∧ x - i ∈ A} =ᵐ[X.law]
        X.shiftedRecord t p i ⁻¹' U := by
    filter_upwards [hr t ht i] with ω hω
    have hz (x k : ℤ) : R (X.shiftedRecord t p i ω) x 0 k ↔
        X.slabWeight t p (x + i) i ω = ↑k := by
      have h' : R (X.shiftedRecord t p i ω) x 0 k ↔
          X.slabWeight t p (x + i) (0 + i) ω = ↑k := hω x 0 k
      simpa only [zero_add] using h'
    change (∃ x q, X.HasScore t p 0 x i ω q ∧ x - i ∈ A) ↔
      ∃ x k : ℤ, R (X.shiftedRecord t p i ω) x 0 k ∧ x ∈ A
    simp only [hz, HasScore, slabWeight]
    constructor
    · rintro ⟨x, _, ⟨k, hk', rfl⟩, hx⟩
      exact ⟨x - i, k, by simpa using hk', hx⟩
    · rintro ⟨x, k, hk', hx⟩
      exact ⟨x + i, _, ⟨k, hk', rfl⟩, by simpa using hx⟩
  have hd := (hk.2.1 a ha p hp y).trans (hk.2.1 0 le_rfl p hp 0).symm
  have h0 := he 0 le_rfl 0
  simp only [sub_zero] at h0
  unfold Measure.real
  rw [measure_congr (he a ha y), measure_congr h0]
  exact congrArg ENNReal.toReal (hd.measure_mem_eq hU)

/-- Except with probability 3 exp(-12 r), every start is within 24 r of the output. -/
theorem depth_tail {a r : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) (y : ℤ) :
    X.law.real {ω | ∃ x q, X.HasScore a r 0 x y ω q ∧ 24 * r < |(x : ℝ) - y|} ≤
      3 * Real.exp (-(12 * r)) := by
  have h := start_law X ha (zero_le_one.trans hr) y {x : ℤ | 24 * r < |(x : ℝ)|}
  simp only [mem_ofPred_eq, Int.cast_sub] at h
  rw [h]
  refine (measureReal_mono ?_).trans ((reach_tail X (zero_le_one.trans hr)
    (z := 24 * r) (by linarith)).trans (le_of_eq (by congr 2; ring)))
  rintro ω ⟨x, q, hx, hz⟩
  exact ⟨x, q, hx, Or.inl hz⟩

end TetrominoDeposition.Mix.LocalMotion
