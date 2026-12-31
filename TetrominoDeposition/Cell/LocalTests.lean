/-
Le Chen. Local tests: measurability, enlargement, unions; and the mean score as a function of
the fraction alone.
-/
module

public import TetrominoDeposition.Cell.ComparisonLaw
public import TetrominoDeposition.Cell.Field

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical

universe v

namespace SpatialTest

variable {A A' : Tag → Set Time} {F : Set ClockField}

theorem IsLocal.measurableSet (h : IsLocal A F) : MeasurableSet F := by
  obtain ⟨D,hD,rfl⟩ := h
  exact region_meas A hD

/-- A test depends only on the launches in its region. -/
theorem IsLocal.agree (h : IsLocal A F) {x x' : ClockField} (e : region A x = region A x') :
    x ∈ F ↔ x' ∈ F := by
  obtain ⟨D,_,rfl⟩ := h
  rw [mem_preimage, mem_preimage, e]

/-- A test local in a region is local in every larger one. -/
theorem IsLocal.mono (h : IsLocal A F) (hA : ∀ p, A p ⊆ A' p) : IsLocal A' F := by
  classical
  obtain ⟨D,hD,rfl⟩ := h
  let g : (Observation → ℕ) → Observation → ℕ := fun z o =>
    if o.2.1 ≤ o.2.2 ∧ Ioc o.2.1 o.2.2 ⊆ A o.1 then z o else 0
  have hg : Measurable g := Measurable.of_eval fun o => by
    by_cases h : o.2.1 ≤ o.2.2 ∧ Ioc o.2.1 o.2.2 ⊆ A o.1
    · simp only [g, h, and_self, ite_true]; exact measurable_pi_apply o
    · simp only [g, h, ite_false]; exact measurable_const
  refine ⟨g ⁻¹' D,hg hD,?_⟩
  rw [← preimage_comp]
  congr 1
  funext x o
  obtain ⟨p,s,t⟩ := o
  by_cases h : s ≤ t ∧ Ioc s t ⊆ A p
  · have h' : s ≤ t ∧ Ioc s t ⊆ A' p := ⟨h.1,h.2.trans (hA p)⟩
    simp only [Function.comp_apply, g, region, h, h', and_self, ite_true]
  · simp only [Function.comp_apply, g, region, h, ite_false]

theorem IsLocal.iUnion {ι : Type*} [Countable ι] {G : ι → Set ClockField}
    (h : ∀ i, IsLocal A (G i)) : IsLocal A (⋃ i, G i) := by
  choose D hD e using h
  exact ⟨⋃ i, D i,MeasurableSet.iUnion hD,by rw [preimage_iUnion]; exact iUnion_congr e⟩

theorem IsLocal.union {G : Set ClockField} (h : IsLocal A F) (g : IsLocal A G) :
    IsLocal A (F ∪ G) := by
  obtain ⟨D,hD,rfl⟩ := h
  obtain ⟨E,hE,rfl⟩ := g
  exact ⟨D ∪ E,hD.union hE,rfl⟩

theorem isLocal_empty (A : Tag → Set Time) : IsLocal A ∅ :=
  ⟨∅,MeasurableSet.empty,rfl⟩

/-- Boxes grow with the window and the radius. -/
lemma box_mono {t l l' : Time} {i i' : ℤ} {R R' : ℝ} (hl : l ≤ l')
    (hR : |(i':ℝ) - i| + R ≤ R') (p : Tag) : box t l i' R p ⊆ box t l' i R' p := by
  rintro v ⟨h₁,h₂⟩
  refine ⟨?_,(tsub_le_tsub_left hl t).trans_lt h₂.1,h₂.2⟩
  have := abs_sub_le (p.1:ℝ) i' i
  linarith

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- The mean score depends only on the fraction. -/
lemma mean_same {Ω' : Type v} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {M : Ω' → Counts} {D : Ω' → Bits} (h : MarkedClocks α P N B) (g : MarkedClocks α Q M D)
    (u : ℝ) (T : Time) : ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 T ω ∂P =
      ∫ ω, scoreFromZero M (marks ∘ D) .output u 0 T ω ∂Q := by
  have hl : IdentDistrib (fun ω => (N ω,marks (B ω))) (fun ω => (M ω,marks (D ω))) P Q :=
    (input_law h g).comp (measurable_fst.prodMk (marks_meas.comp measurable_snd))
  have e := (hl.comp scores_meas).comp (observe_meas .output u T 0).fst
  have e₁ : (fun ω => scoreFromZero N (marks ∘ B) .output u 0 T ω) =ᵐ[P]
      fun ω => (observe .output u T 0 (readScores (N ω,marks (B ω)))).1 := by
    filter_upwards [search_event h.1] with ω hω
    rw [scores_eq hω.1 hω.2]; rfl
  have e₂ : (fun ω => scoreFromZero M (marks ∘ D) .output u 0 T ω) =ᵐ[Q]
      fun ω => (observe .output u T 0 (readScores (M ω,marks (D ω)))).1 := by
    filter_upwards [search_event g.1] with ω hω
    rw [scores_eq hω.1 hω.2]; rfl
  rw [integral_congr_ae e₁, integral_congr_ae e₂]
  exact e.integral_eq

lemma mean_exists (α : unitInterval) : ∃ m : ℝ → Time → ℝ, ∀ (Ω : Type v) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
    MarkedClocks α P N B → ∀ u T, ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 T ω ∂P = m u T := by
  obtain ⟨S,_,Q,_,M,D,g⟩ := bits_exist.{v} α
  exact ⟨fun u T => ∫ ω, scoreFromZero M (marks ∘ D) .output u 0 T ω ∂Q,
    fun Ω _ P _ N B h u T => mean_same h g u T⟩

end SpatialTest

end TetrominoDeposition.Cell
