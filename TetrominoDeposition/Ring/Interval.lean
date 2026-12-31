/-
Le Chen. Averaging the finite-word search over an independent interval. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Ring.ModelTarget
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω]

lemma disjoint_mass_sum (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (ma : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    HasSum (fun i => P.real (A i)) (P.real (⋃ i, A i)) := by
  have he : ∑' i, P (A i) = P (⋃ i, A i) := (measure_iUnion hd ma).symm
  have hf : ∑' i, P (A i) ≠ ∞ := by rw [he]; exact measure_ne_top _ _
  have h := ENNReal.hasSum_toReal hf
  rw [← ENNReal.tsum_toReal_eq (fun i => measure_ne_top P (A i)),he] at h
  exact h

variable {S : Type*} [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The start and length may be dependent. Sum over starts first
because the deterministic estimate depends only on the length. -/
lemma interval_average {X : Ω → S} {j m : Ω → ℕ} {Q : Measure ℕ} {b : ℝ}
    (mX : Measurable X) (mj : Measurable j) (mm : Measurable m)
    (hi : IndepFun (fun ω => (j ω,m ω)) X P) (hm : HasLaw m Q P)
    (E : ℕ → ℕ → Set S) (mE : ∀ i n, MeasurableSet (E i n))
    (f : ℕ → ℝ) (hb : ∀ i n, P.real {ω | X ω ∈ E i n} ≤ f n)
    (hs : HasSum (fun n => Q.real {n} * f n) b) :
    P.real {ω | X ω ∈ E (j ω) (m ω)} ≤ b := by
  let C (n i : ℕ) := (fun ω => (j ω,m ω)) ⁻¹' {(i,n)}
  let A (n i : ℕ) := C n i ∩ X ⁻¹' E i n
  let B (n : ℕ) := ⋃ i, A n i
  have coord {n i : ℕ} {ω : Ω} (h : ω ∈ C n i) : j ω = i ∧ m ω = n := Prod.mk.inj h
  have mc (n i) : MeasurableSet (C n i) := (mj.prodMk mm) (measurableSet_singleton (i,n))
  have ma (n i) : MeasurableSet (A n i) := (mc n i).inter (mX (mE i n))
  have mb (n) : MeasurableSet (B n) := MeasurableSet.iUnion (ma n)
  have dc (n) : Pairwise (Disjoint on C n) := by
    intro i l hil
    exact Set.disjoint_left.mpr fun _ hx hy => hil ((coord hx).1.symm.trans (coord hy).1)
  have da (n) : Pairwise (Disjoint on A n) := by
    intro i l hil
    exact (dc n hil).mono inter_subset_left inter_subset_left
  have length_eq {n : ℕ} {ω : Ω} (h : ω ∈ B n) : m ω = n :=
    (coord (mem_iUnion.mp h).choose_spec.1).2
  have db : Pairwise (Disjoint on B) := by
    intro n l hnl
    exact Set.disjoint_left.mpr fun _ hx hy => hnl ((length_eq hx).symm.trans (length_eq hy))
  have cover : {ω | X ω ∈ E (j ω) (m ω)} = ⋃ n, B n := by
    ext ω
    constructor
    · exact fun h => mem_iUnion.mpr ⟨m ω,mem_iUnion.mpr ⟨j ω,rfl,h⟩⟩
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      obtain ⟨i,hc,he⟩ := mem_iUnion.mp hn
      change X ω ∈ E (j ω) (m ω)
      rw [(coord hc).1,(coord hc).2]
      exact he
  rw [cover]
  refine hasSum_le (fun n => ?_) (disjoint_mass_sum P B mb db) hs
  have hc : ⋃ i, C n i = m ⁻¹' {n} := by
    ext ω
    exact ⟨fun h => (coord (mem_iUnion.mp h).choose_spec).2,
      fun h => mem_iUnion.mpr ⟨j ω,congrArg (Prod.mk (j ω)) (show m ω = n from h)⟩⟩
  have hn := disjoint_mass_sum P (C n) (mc n) (dc n)
  have he : P.real (m ⁻¹' {n}) = Q.real {n} :=
    hm.measureReal_eq (p := fun k => k = n) (measurableSet_singleton n)
  rw [hc,he] at hn
  refine hasSum_le (fun i => ?_) (disjoint_mass_sum P (A n) (ma n) (da n))
    (hn.mul_right (f n))
  have hp : P.real (A n i) = P.real (C n i) * P.real (X ⁻¹' E i n) := by
    simp only [A,C,measureReal_def,hi.measure_inter_preimage_eq_mul {(i,n)} (E i n)
      (measurableSet_singleton _) (mE i n),ENNReal.toReal_mul]
  exact hp.trans_le (mul_le_mul_of_nonneg_left (hb i n) measureReal_nonneg)

end TetrominoDeposition.Ring
