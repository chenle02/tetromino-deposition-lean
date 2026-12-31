module

public import TetrominoDeposition.Cell.FixedMeetLower.Replay

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell.MeetBound

open Graphical

variable {k : ℕ} {s : Time} {n : Counts} {b : Bits} {S U : Set Point} {y : ℤ} {a : ℝ}

def site (m : ℕ) (j : Bool) : ℤ := if j then 0 else m

def family (s : Time) (m : ℕ) (a : ℝ) (k : ℕ) : Set (Bool → Test k) :=
  {c | Separate c ∧ ∀ j x, Accepts true (c j) x → x ∈ Marginal s k (site m j) a}

def joint (s : Time) (m : ℕ) (a : ℝ) (k : ℕ) : Set (Index k → Bool) :=
  {x | Succeeds true (family s m a k) (fun _ => x)}

lemma eventually_fit (h : GoodRecord n b s y a S) :
    ∀ᶠ k in atTop, Fits s k S := by
  obtain ⟨_,_,hr,_⟩ := h
  exact fits hr.1 (fun i hi => (hr.2.1 i hi).1)

lemma eventually_joint (hn : good n) {m : ℕ} (hs : GoodRecord n b s 0 a S)
    (hu : GoodRecord n b s m a U) (hd : Disjoint S U) :
    ∀ᶠ k in atTop, bits s k n b ∈ joint s m a k := by
  have both : ∀ᶠ k in atTop, Fits s k (S ∪ U) := by
    obtain ⟨_,_,hr,_⟩ := hs
    obtain ⟨_,_,hr',_⟩ := hu
    exact fits (hr.1.union hr'.1) fun p hp =>
      hp.elim (fun h => (hr.2.1 p h).1) fun h => (hr'.2.1 p h).1
  filter_upwards [eventually_fit hs,eventually_fit hu,both] with k hS hU hB
  let c : Bool → Test k := fun j => if j then ask s k S else ask s k U
  have sep : Separate c := by
    have test : ∀ V, ∀ i : Index k, ask s k V i ≠ none → Used s V i := by
      intro V i hi
      by_contra h
      simp [ask,h] at hi
    intro i j l hj hl
    cases j <;> cases l
    · rfl
    · exact (separate_bits hB hd i (test S i hl) (test U i hj)).elim
    · exact (separate_bits hB hd i (test S i hj) (test U i hl)).elim
    · rfl
  refine ⟨c,⟨sep,?_⟩,?_⟩
  · rintro (_|_) x h
    · exact sufficient hu hU h
    · exact sufficient hs hS h
  · rintro (_|_)
    · exact accepts_record hn hu
    · exact accepts_record hn hs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

def sample (s : Time) (k : ℕ) (N : Ω → Counts) (B : Ω → Bits) (ω : Ω) :=
  bits s k (N ω) (B ω)

omit [IsProbabilityMeasure P] in
lemma sample_meas (hc : MarkedClocks α P N B) (s : Time) (k : ℕ) :
    Measurable (sample s k N B) := by
  apply Measurable.of_eval
  intro i
  have h := (measurable_pi_apply (index i)).comp ((onGrid_meas (grid s k)).comp (clocks_meas hc))
  exact (measurable_of_countable (fun x : ℕ => decide (x ≠ 0))).comp h

lemma sample_indep (hc : MarkedClocks α P N B) (s : Time) (k : ℕ) :
    iIndepFun (fun i ω => sample s k N B ω i) P := by
  have h := (onGrid_indep hc (tick_mono 0 (mesh 0 s k))).precomp (index_inj k)
  exact h.comp (fun _ (x : ℕ) => decide (x ≠ 0)) (fun _ => measurable_of_countable _)

end TetrominoDeposition.Cell.MeetBound
