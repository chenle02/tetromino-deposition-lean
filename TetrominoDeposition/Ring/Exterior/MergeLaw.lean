/-
Le Chen. The merged field of two independent copies has the law of one field on the lines the
ring reads: independence of disjoint sets of lines. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Exterior.Target
public import TetrominoDeposition.Ring.FourSites.Readers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring.Exterior

open Graphical Confined Lift FourCover FourSites Crossing

open scoped Classical in
/-- Take the observations at tags in T from the first record and the others
from the second. -/
def comb (T : Set ℤ) (D₁ D₂ : Cell.Observation → ℕ) : Cell.Observation → ℕ :=
  fun o => if o.1.1 ∈ T then D₁ o else D₂ o

lemma comb_meas (T : Set ℤ) :
    Measurable fun D : (Cell.Observation → ℕ) × (Cell.Observation → ℕ) => comb T D.1 D.2 := by
  classical
  refine Measurable.of_eval fun o => ?_
  by_cases h : o.1.1 ∈ T
  · simp only [comb, h, ↓reduceIte]
    exact (measurable_pi_apply o).comp measurable_fst
  · simp only [comb, h, ↓reduceIte]
    exact (measurable_pi_apply o).comp measurable_snd

lemma merge_meas (L : ℕ) :
    Measurable fun Y : Cell.ClockField × Cell.ClockField => merge L Y.1 Y.2 := by
  classical
  refine Measurable.of_eval fun p => ?_
  by_cases h : p.1 ∈ exterior L
  · simp only [merge, h, ↓reduceIte]
    exact (measurable_pi_apply p).comp measurable_fst
  · simp only [merge, h, ↓reduceIte]
    exact (measurable_pi_apply p).comp measurable_snd

/-- The full region splits into the exterior tags and the others. -/
lemma region_split (T : Set ℤ) (s t : Time) (Y : Cell.ClockField) :
    Cell.region (tagRegion univ s t) Y =
      comb T (Cell.region (tagRegion T s t) Y) (Cell.region (tagRegion Tᶜ s t) Y) := by
  classical
  funext o
  rcases o with ⟨p, a, b⟩
  by_cases h : p.1 ∈ T
  · simp [comb, Cell.region, tagRegion, h]
  · simp [comb, Cell.region, tagRegion, h]

lemma region_merge_ext (L : ℕ) (s t : Time) (e x : Cell.ClockField) :
    Cell.region (tagRegion (exterior L) s t) (merge L e x) =
      Cell.region (tagRegion (exterior L) s t) e := by
  classical
  funext o
  rcases o with ⟨p, a, b⟩
  by_cases h : p.1 ∈ exterior L
  · simp [Cell.region, tagRegion, merge, h]
  · simp only [Cell.region, tagRegion, h, ↓reduceIte]
    rw [empty_zero, empty_zero]

lemma region_merge_int (L : ℕ) (s t : Time) (e x : Cell.ClockField) :
    Cell.region (tagRegion (exterior L)ᶜ s t) (merge L e x) =
      Cell.region (tagRegion (exterior L)ᶜ s t) x := by
  classical
  funext o
  rcases o with ⟨p, a, b⟩
  by_cases h : p.1 ∈ exterior L
  · simp only [Cell.region, tagRegion, mem_compl_iff, h, not_true_eq_false, ↓reduceIte]
    rw [empty_zero, empty_zero]
  · simp [Cell.region, tagRegion, merge, h]

/-- The ring reader as a function of the two region readers. -/
def ringOf (L : ℕ) (D : (Cell.Observation → ℕ) × (Cell.Observation → ℕ)) :
    Cell.Observation → ℕ :=
  pull L univ (comb (exterior L) D.1 D.2)

lemma ringOf_meas (L : ℕ) : Measurable (ringOf L) :=
  (pull_meas L univ).comp (comb_meas (exterior L))

lemma ringData_split (L : ℕ) (s t : Time) (Y : Cell.ClockField) :
    ringData L univ s t Y = ringOf L (Cell.region (tagRegion (exterior L) s t) Y,
      Cell.region (tagRegion (exterior L)ᶜ s t) Y) := by
  rw [ringData_pull (T := univ) (fun y _ => mem_univ _), region_split (exterior L)]
  rfl

lemma ringData_merge (L : ℕ) (s t : Time) (e x : Cell.ClockField) :
    ringData L univ s t (merge L e x) = ringOf L (Cell.region (tagRegion (exterior L) s t) e,
      Cell.region (tagRegion (exterior L)ᶜ s t) x) := by
  rw [ringData_split, region_merge_ext, region_merge_int]

variable {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts} {K : Ω → Cell.Bits}

/-- Under two independent copies (ω', ω) ~ P ⊗ P, the
field with the exterior clocks of ω' and the interior clocks of ω has the
law of one field as far as the ring reads it, on every window (s,t]. -/
theorem merge_law (hm : MarkedClocks α P N K) (L : ℕ) (s t : Time) :
    Measure.map (fun q : Ω × Ω => ringData L univ s t
        (merge L (Cell.fieldOf (N q.1) (K q.1)) (Cell.fieldOf (N q.2) (K q.2)))) (P.prod P) =
      Measure.map (fun ω => ringData L univ s t (Cell.fieldOf (N ω) (K ω))) P := by
  classical
  have hX : Measurable fun ω => Cell.fieldOf (N ω) (K ω) := (Cell.freshRegions α Ω P N K hm).1
  set R₁ := fun ω => Cell.region (tagRegion (exterior L) s t) (Cell.fieldOf (N ω) (K ω))
  set R₂ := fun ω => Cell.region (tagRegion (exterior L)ᶜ s t) (Cell.fieldOf (N ω) (K ω))
  have h₁ : Measurable R₁ := (Cell.region_meas _).comp hX
  have h₂ : Measurable R₂ := (Cell.region_meas _).comp hX
  have hind : IndepFun R₁ R₂ P := tags_indep hm disjoint_compl_right s t
  have hpair : P.map (fun ω => (R₁ ω, R₂ ω)) = (P.map R₁).prod (P.map R₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable).mp hind
  have hprod : (P.map R₁).prod (P.map R₂) = (P.prod P).map (Prod.map R₁ R₂) :=
    Measure.map_prod_map P P h₁ h₂
  have eL : (fun q : Ω × Ω => ringData L univ s t
      (merge L (Cell.fieldOf (N q.1) (K q.1)) (Cell.fieldOf (N q.2) (K q.2)))) =
      ringOf L ∘ Prod.map R₁ R₂ := by
    funext q
    exact ringData_merge L s t _ _
  have eR : (fun ω => ringData L univ s t (Cell.fieldOf (N ω) (K ω))) =
      ringOf L ∘ fun ω => (R₁ ω, R₂ ω) := by
    funext ω
    exact ringData_split L s t _
  rw [eL, eR, ← Measure.map_map (ringOf_meas L) (h₁.prodMap h₂),
    ← Measure.map_map (ringOf_meas L) (h₁.prodMk h₂), hpair, hprod]

end TetrominoDeposition.Ring.Exterior
