/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.FuturePattern

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

variable {M : Ω → Marks} {a b : Time}

def multipleSet (K : Finset ℤ) (a : Time) : Set Catalogue :=
  {v | v ∉ quietSet K a ∧ ∀ p ∈ tags K, v ∉ singleSet K a p}

lemma multiple_meas (K : Finset ℤ) (a : Time) : MeasurableSet (multipleSet K a) :=
  (quiet_meas K a).compl.inter (test_forall fun p : Tag =>
    test_imp (test_const (p ∈ tags K)) (single_meas K a p).compl)

variable {x : Catalogue} {q : Tag}

lemma single_quiet (hp : p ∈ tags K) (hx : x ∈ singleSet K a p) :
    x ∉ quietSet K a := by
  intro he
  have hi := (Finset.mem_product.mp hp).1
  have hs := pattern_iff.mp hx.1 p.1 hi
  have hq := pattern_iff.mp he p.1 hi
  simp [spikeCount] at hs
  exact one_ne_zero (hs.symm.trans hq)

lemma single_unique (hp : p ∈ tags K) (hx : x ∈ singleSet K a p)
    (hy : x ∈ singleSet K a q) : p = q := by
  obtain ⟨i,e⟩ := p
  obtain ⟨j,d⟩ := q
  have hi : i ∈ K := (Finset.mem_product.mp hp).1
  have he := (pattern_iff.mp hx.1 i hi).symm.trans (pattern_iff.mp hy.1 i hi)
  have hij : j = i := by
    by_contra hne
    simp [spikeCount,hne] at he
  subst j
  have hd : cell e = cell d := hx.2.symm.trans hy.2
  exact congrArg (Prod.mk i) (congrArg Prod.snd hd)

lemma pattern_cases (K : Finset ℤ) (a : Time) (x : Catalogue) (v : ℝ) :
    v = (multipleSet K a).indicator (fun _ => v) x +
      (quietSet K a).indicator (fun _ => v) x +
      ∑ p ∈ tags K, (singleSet K a p).indicator (fun _ => v) x := by
  by_cases hs : ∃ p ∈ tags K, x ∈ singleSet K a p
  · obtain ⟨p,hp,hx⟩ := hs
    have hm : x ∉ multipleSet K a := fun h => h.2 p hp hx
    rw [indicator_of_notMem hm,indicator_of_notMem (single_quiet hp hx),
      Finset.sum_eq_single_of_mem p hp,indicator_of_mem hx,zero_add,zero_add]
    exact fun q _ hq => indicator_of_notMem
      (fun hy => hq (single_unique hp hx hy).symm) _
  push Not at hs
  rw [Finset.sum_eq_zero (fun p hp => indicator_of_notMem (hs p hp) _),add_zero]
  by_cases hq : x ∈ quietSet K a
  · rw [indicator_of_mem hq,indicator_of_notMem
      (show x ∉ multipleSet K a from fun h => h.1 hq),zero_add]
  · rw [indicator_of_notMem hq,indicator_of_mem
      (show x ∈ multipleSet K a from ⟨hq,hs⟩),add_zero]

end TetrominoDeposition.Cell
