/-
Le Chen. Rate-two candidates with independent fair retention. For the fixed-fraction meeting
argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.DoubleTime

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {K : Bits} {i : ℤ} {t s : Time} {w : Set Time} {k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits}

lemma candidates_regular (hn : regular n) : regular (candidates n) := by
  intro i
  refine ⟨by simp [candidates,(hn i).1],(hn i).2.1.comp double_strict.monotone,
    candidates_cadlag hn i,?_,?_⟩
  · intro T
    apply (((hn i).2.2.2.1 (2*T)).preimage double_strict.injective.injOn).subset
    rintro u ⟨hu,hr⟩
    exact ⟨double_strict.monotone hu,(candidates_ring hn).mp hr⟩
  · intro t hr
    obtain ⟨he,ha⟩ := (hn i).2.2.2.2 _ ((candidates_ring hn).mp hr)
    exact ⟨by rw [candidates_left hn hr.1]; exact he,fun j hj => by
      rw [candidates_left hn hr.1]
      exact ha j hj⟩

lemma chain_double (hn : regular n) {d : Set Time} (hw : ∀ u ∈ w, 2*u ∈ d)
    (hx : chain (candidates n) s k i w) :
    chain n (2*s) k i d := by
  induction k generalizing i w d with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,j,hj,hr,c,hc,ht⟩ := hx
    refine ⟨2*u,hw _ hu,j,hj,(candidates_ring hn).mp hr,c,hc,?_⟩
    exact ih (w:=Ioo s u) (fun _ hv => ⟨double_strict hv.1,double_strict hv.2⟩) ht

lemma candidates_good (hn : good n) : good (candidates n) := by
  refine ⟨candidates_regular hn.1,?_⟩
  intro s t hst i
  obtain ⟨k,hk⟩ := hn.2 (2*s) (2*t) (double_strict.monotone hst) i
  refine ⟨k,fun hc => hk (chain_double hn.1 ?_ hc)⟩
  exact fun _ hu => ⟨double_strict hu.1,double_strict.monotone hu.2⟩

end TetrominoDeposition.Cell
