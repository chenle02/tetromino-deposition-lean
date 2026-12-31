/-
Le Chen. Readers for the four-site event: restriction of the ring reader to a set of lifts,
and independence of readers on disjoint sets of residues. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourCover.Events
public import TetrominoDeposition.Cell.FreshClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring.FourSites

open Graphical Confined Lift FourCover

open scoped Classical in
/-- Keep the observations at lifts in J and set the others to zero. -/
def restrict (J : Set ℤ) (D : Cell.Observation → ℕ) : Cell.Observation → ℕ :=
  fun o => if o.1.1 ∈ J then D o else 0

open scoped Classical in
/-- Read at a lift in J the observation of its residue; zero elsewhere. -/
def pull (L : ℕ) (J : Set ℤ) (D : Cell.Observation → ℕ) : Cell.Observation → ℕ :=
  fun o => if o.1.1 ∈ J then D ((rep L o.1.1, o.1.2), o.2.1, o.2.2) else 0

open scoped Classical in
/-- Both colours at the residues in T, observed on subintervals of (s,t]. -/
def tagRegion (T : Set ℤ) (s t : Time) : Cell.Tag → Set Time :=
  fun p => if p.1 ∈ T then Ioc s t else ∅

lemma restrict_meas (J : Set ℤ) : Measurable (restrict J) := by
  classical
  refine Measurable.of_eval fun o => ?_
  by_cases h : o.1.1 ∈ J
  · simp only [restrict, ite_eq_left h]
    exact measurable_pi_apply o
  · simp only [restrict, ite_eq_right h]
    exact measurable_const

lemma pull_meas (L : ℕ) (J : Set ℤ) : Measurable (pull L J) := by
  classical
  refine Measurable.of_eval fun o => ?_
  by_cases h : o.1.1 ∈ J
  · simp only [pull, ite_eq_left h]
    exact measurable_pi_apply _
  · simp only [pull, ite_eq_right h]
    exact measurable_const

/-- An observation of an interval inside the empty set is zero. -/
lemma empty_zero (f : Time → ℕ) (a b : Time) [Decidable (a ≤ b ∧ Ioc a b ⊆ (∅ : Set Time))] :
    (if a ≤ b ∧ Ioc a b ⊆ (∅ : Set Time) then f b - f a else 0) = 0 := by
  by_cases h : a ≤ b ∧ Ioc a b ⊆ (∅ : Set Time)
  · rw [ite_eq_left h]
    have hab : a = b := by
      refine le_antisymm h.1 (not_lt.mp fun hlt => ?_)
      simpa using h.2 ⟨hlt, le_rfl⟩
    rw [hab, Nat.sub_self]
  · rw [ite_eq_right h]

/-- The ring reader on J is the restriction of the reader on all lifts. -/
lemma ringData_restrict (L : ℕ) (J : Set ℤ) (s t : Time) (Y : Cell.ClockField) :
    ringData L J s t Y = restrict J (ringData L univ s t Y) := by
  classical
  funext o
  rcases o with ⟨⟨y, c⟩, a, b⟩
  by_cases hy : y ∈ J
  · simp only [restrict, ringData, Cell.region, ite_eq_left hy, mem_univ, ite_true]
  · simp only [restrict, ringData, Cell.region, ite_eq_right hy]
    exact empty_zero _ a b

/-- The ring reader on J reads the residues of J through the raw field. -/
lemma ringData_pull {L : ℕ} {J T : Set ℤ} (hT : ∀ y ∈ J, rep L y ∈ T) (s t : Time)
    (Y : Cell.ClockField) :
    ringData L J s t Y = pull L J (Cell.region (tagRegion T s t) Y) := by
  classical
  funext o
  rcases o with ⟨⟨y, c⟩, a, b⟩
  by_cases hy : y ∈ J
  · simp only [pull, ringData, Cell.region, tagRegion, ite_eq_left hy, ite_eq_left (hT y hy)]
  · simp only [pull, ringData, Cell.region, ite_eq_right hy]
    exact empty_zero _ a b

variable {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {K : Ω → Cell.Bits}

/-- Readers of disjoint sets of residues are independent. -/
lemma tags_indep (hm : MarkedClocks α P N K) {T₁ T₂ : Set ℤ} (hT : Disjoint T₁ T₂)
    (s t : Time) :
    IndepFun (fun ω => Cell.region (tagRegion T₁ s t) (Cell.fieldOf (N ω) (K ω)))
      (fun ω => Cell.region (tagRegion T₂ s t) (Cell.fieldOf (N ω) (K ω))) P := by
  classical
  let A : Bool → Cell.Tag → Set Time := fun i => cond i (tagRegion T₁ s t) (tagRegion T₂ s t)
  have hd : ∀ p, Pairwise fun i j => Disjoint (A i p) (A j p) := by
    have key : ∀ p : Cell.Tag, Disjoint (tagRegion T₁ s t p) (tagRegion T₂ s t p) := by
      intro p
      unfold tagRegion
      by_cases h₁ : p.1 ∈ T₁
      · have h₂ : p.1 ∉ T₂ := fun h₂ => Set.disjoint_left.mp hT h₁ h₂
        rw [ite_eq_left h₁, ite_eq_right h₂]
        exact disjoint_bot_right
      · rw [ite_eq_right h₁]
        exact disjoint_bot_left
    intro p i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact (key p).symm
    · exact key p
    · exact absurd rfl hij
  have h := ((Cell.freshRegions α Ω P N K hm).2.1 Bool A hd).2
  exact h.indepFun (i := true) (j := false) (by decide)

end TetrominoDeposition.Ring.FourSites
