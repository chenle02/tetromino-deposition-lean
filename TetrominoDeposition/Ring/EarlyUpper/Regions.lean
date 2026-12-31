/-
Le Chen. The local data on a window is a relabelled region reading of the ring clocks. Book,
Chapter 17 (sites far apart read disjoint clocks).
-/
module

public import TetrominoDeposition.Ring.ConfinedLaw.Target
public import TetrominoDeposition.Cell.Field

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring.EarlyUpper

open Graphical Lift Confined

open scoped Classical in
/-- The clock region read by the window J on (s,t]: both colours at the sites of J mod L. -/
def ringRegion (L : ℕ) (J : Set ℤ) (s t : Time) : Cell.Tag → Set Time :=
  fun p => if p.1 ∈ rep L '' J then Ioc s t else ∅

open scoped Classical in
/-- Relabelling: an observation at the lift z ∈ J reads the site rep L z. -/
def relabel (L : ℕ) (J : Set ℤ) (D : Cell.Observation → ℕ) : Cell.Observation → ℕ :=
  fun o => if o.1.1 ∈ J then D ((rep L o.1.1, o.1.2), o.2) else 0

lemma relabel_meas (L : ℕ) (J : Set ℤ) : Measurable (relabel L J) := by
  classical
  refine Measurable.of_eval fun o => ?_
  by_cases h : o.1.1 ∈ J
  · simp only [relabel, h, ↓reduceIte]
    exact measurable_pi_apply _
  · simp only [relabel, h, ↓reduceIte]
    exact measurable_const

lemma localData_region (L : ℕ) [NeZero L] (J : Set ℤ) (s t : Time) (n : Counts)
    (b : Cell.Bits) :
    localData J s t (rep L) n b = relabel L J (Cell.region (ringRegion L J s t) (Cell.fieldOf n b)) := by
  classical
  funext o
  rcases o with ⟨⟨z,e⟩,u,v⟩
  dsimp only [localData, relabel, ringRegion, Cell.region]
  by_cases hz : z ∈ J
  · have hr : rep L z ∈ rep L '' J := ⟨z,hz,rfl⟩
    simp only [hz, hr, ↓reduceIte]
  · simp only [hz, ↓reduceIte]
    by_cases huv : u = v
    · subst v
      simp only [tsub_self, ite_self]
    · have hh : ¬(u ≤ v ∧ Ioc u v ⊆ (∅ : Set Time)) := by
        rintro ⟨hle,hsub⟩
        exact hsub (show v ∈ Ioc u v from ⟨hle.lt_of_ne huv,le_rfl⟩)
      rw [ite_eq_right hh]

/-- Windows with disjoint projections read disjoint regions, at every tag. -/
lemma ringRegion_disjoint {L : ℕ} {J J' : Set ℤ} (h : Disjoint (rep L '' J) (rep L '' J'))
    (s t : Time) (p : Cell.Tag) :
    Disjoint (ringRegion L J s t p) (ringRegion L J' s t p) := by
  classical
  simp only [ringRegion]
  by_cases h1 : p.1 ∈ rep L '' J
  · have h2 : p.1 ∉ rep L '' J' := Set.disjoint_left.mp h h1
    simp only [h1, h2, ↓reduceIte, disjoint_empty]
  · simp only [h1, ↓reduceIte, empty_disjoint]

open scoped Classical in
/-- Masking: keep the observations at lifts of J. -/
def mask (J : Set ℤ) (D : Cell.Observation → ℕ) : Cell.Observation → ℕ :=
  fun o => if o.1.1 ∈ J then D o else 0

lemma mask_meas (J : Set ℤ) : Measurable (mask J) := by
  classical
  refine Measurable.of_eval fun o => ?_
  by_cases h : o.1.1 ∈ J
  · simp only [mask, h, ↓reduceIte]
    exact measurable_pi_apply _
  · simp only [mask, h, ↓reduceIte]
    exact measurable_const

/-- The data of a smaller window is the masked data of a larger one. -/
lemma localData_mask {J J' : Set ℤ} (hJ : J ⊆ J') (s t : Time) (e : ℤ → ℤ) (n : Counts)
    (b : Cell.Bits) :
    localData J s t e n b = mask J (localData J' s t e n b) := by
  classical
  funext o
  rcases o with ⟨⟨z,c⟩,u,v⟩
  dsimp only [localData, mask, Cell.region]
  by_cases hz : z ∈ J
  · simp only [hz, hJ hz, ↓reduceIte]
  · simp only [hz, ↓reduceIte]
    by_cases huv : u = v
    · subst v
      simp only [tsub_self, ite_self]
    · have hh : ¬(u ≤ v ∧ Ioc u v ⊆ (∅ : Set Time)) := by
        rintro ⟨hle,hsub⟩
        exact hsub (show v ∈ Ioc u v from ⟨hle.lt_of_ne huv,le_rfl⟩)
      rw [ite_eq_right hh]

end TetrominoDeposition.Ring.EarlyUpper
