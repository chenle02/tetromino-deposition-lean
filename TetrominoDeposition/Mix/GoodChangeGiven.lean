/-
Le Chen. Proof of `GoodChangeSupply`, first part: the old clocks outside
the box are fixed. A test of the field with one box redrawn is, given the old field, a test of
the new clocks; Fubini and Markov give the event of the old clocks to exclude. Book, Chapter
19 ("Suitability").
-/
module

public import TetrominoDeposition.Mix.ReturnTarget
public import TetrominoDeposition.Mix.CutSwapLaw

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time)
open Ages (Diagram)
open Cell (ClockField clocksOf clocks_meas)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The field of ω. -/
def field (ω : S) : Counts × Noise := (eClocks X ω, sNoise X ω)

/-- The field of the first point with the box Z × (A,B] of the second. -/
def swapped (Z : Set ℤ) (A B : Time) (p : S × S) : Counts × Noise :=
  (swapCounts Z A B (eClocks X p.1) (eClocks X p.2), swapNoise Z A B (sNoise X p.1) (sNoise X p.2))

/-- The sticky clocks and the noise, read from the marked clocks. -/
def readField (x : ClockField) : Counts × Noise :=
  (fun i s => x (i,true) (X.physical s), fun i s => X.d * x (i,false) (X.physical s) - X.drift * s)

lemma readField_meas : Measurable (readField X) := by
  refine Measurable.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun s => ?_)
    (Measurable.of_eval fun i => Measurable.of_eval fun s => ?_)
  · fun_prop
  · have : Measurable fun x : ClockField => (x (i,false) (X.physical s) : ℝ) :=
      measurable_from_top.comp (by fun_prop)
    exact (this.const_mul _).sub_const _

lemma field_read (ω : S) : field X ω = readField X (clocksOf X.N X.B ω) := rfl

lemma given_field_meas : Measurable (field X) := (readField_meas X).comp (clocks_meas X.clocks)

/-- The field with a redrawn box has the law of the field. -/
theorem swapped_law (Z : Set ℤ) {A B : Time} (h : A ≤ B) :
    (X.law.prod X.law).map (swapped X Z A B) = fieldLaw X := by
  have e : swapped X Z A B =ᵐ[X.law.prod X.law] readField X ∘ swapField X Z A B := by
    filter_upwards [swap_reads X Z h, swap_real X Z h] with p hp hq
    have k : clocksOf (swapDiagram X Z h).N (swapDiagram X Z h).B p = swapField X Z A B p := hq.2
    change _ = readField X (swapField X Z A B p)
    rw [← k]
    exact (Prod.ext hp.1 hp.2).symm
  rw [Measure.map_congr e, ← Measure.map_map (readField_meas X) (swapField_meas X Z A B),
    swapField_law X Z h, Measure.map_map (readField_meas X) (clocks_meas X.clocks)]
  rfl

lemma swapped_meas (Z : Set ℤ) (A B : Time) : Measurable (swapped X Z A B) := by
  have m := given_field_meas X
  have m₁ : Measurable fun p : S × S => field X p.1 := m.comp measurable_fst
  have m₂ : Measurable fun p : S × S => field X p.2 := m.comp measurable_snd
  exact ((swapCounts_measurable Z A B).comp (m₁.fst.prodMk m₂.fst)).prodMk
    ((swapNoise_measurable Z A B).comp (m₁.snd.prodMk m₂.snd))

lemma fieldBox_meas (x₀ : ℤ) (R : ℝ) (s l : Time) : Measurable (fieldBox x₀ R s l) := by
  refine Measurable.of_eval fun z => Measurable.of_eval fun t => ?_
  unfold fieldBox boxInput
  fun_prop

/-- Two box inputs put together: the second at the sites of Z. -/
def merge {Y : Set ℤ} (Z : Set ℤ) (u v : Y → Time → ℕ × ℝ) : Y → Time → ℕ × ℝ := by
  classical
  exact fun z => if z.1 ∈ Z then v z else u z

lemma merge_meas {Y : Set ℤ} (Z : Set ℤ) :
    Measurable fun p : (Y → Time → ℕ × ℝ) × (Y → Time → ℕ × ℝ) => merge Z p.1 p.2 := by
  classical
  refine Measurable.of_eval fun z => ?_
  by_cases hz : z.1 ∈ Z
  · simp only [merge, hz, ite_true]; fun_prop
  · simp only [merge, hz, ite_false]; fun_prop

/-- The box of the redrawn field shows the new clocks on Z and the old ones elsewhere. -/
lemma fieldBox_swapped {Z : Set ℤ} (x₀ : ℤ) (R : ℝ) (s l : Time) {p : S × S}
    (h₁ : ∀ i, Monotone (eClocks X p.1 i)) (h₂ : ∀ i, Monotone (eClocks X p.2 i)) :
    fieldBox x₀ R s l (swapped X Z s (s + l) p) =
      merge Z (fieldBox x₀ R s l (field X p.1)) (fieldBox x₀ R s l (field X p.2)) := by
  classical
  have hs : s ≤ s + l := le_self_add
  funext z t
  by_cases hz : z.1 ∈ Z
  · have hA : s ≤ clampTime s (s+l) t := le_min (le_max_left _ _) hs
    have c₁ : clampTime s (s+l) (clampTime s (s+l) t) = clampTime s (s+l) t :=
      clamp_mid hA (min_le_right _ _)
    have c₂ : clampTime s (s+l) s = s := clamp_low hs le_rfl
    have k₁ := h₁ z hA
    have k₂ := h₂ z hA
    simp only [merge, hz, ite_true, fieldBox, boxInput, swapped, field, swapCounts_in hz,
      swapNoise_in hz, c₁, c₂]
    refine Prod.ext ?_ ?_
    · dsimp only; omega
    · dsimp only; ring
  · simp only [merge, hz, ite_false, fieldBox, boxInput, swapped, field, swapCounts_out hz,
      swapNoise_out hz]

/-- On the box itself only the new clocks are seen. -/
lemma merge_self {Z : Set ℤ} (u v : Z → Time → ℕ × ℝ) : merge Z u v = v := by
  classical
  funext z
  simp [merge]

lemma clocks_mono : ∀ᵐ ω ∂X.law, ∀ i, Monotone (eClocks X ω i) := by
  filter_upwards [Cell.search_event X.clocks.1] with ω h i s t hst
  exact (Cell.field_sites h.1.1 (X.B ω) (i,true)).2.1 (physical_mono X hst)

/-- **Given the old clocks.** The first test reads only the redrawn box, the second a larger
region. Outside an event G of the old clocks, whose chance is at most that of the second test
divided by δ, the new clocks pass the first test and avoid the second with chance at least that of
the first test less δ. -/
theorem given_old (x₀ : ℤ) (w R : ℝ) (s l : Time)
    {F₁ : Set (closeSites x₀ w → Time → ℕ × ℝ)} {F₂ : Set (closeSites x₀ R → Time → ℕ × ℝ)}
    (m₁ : MeasurableSet F₁) (m₂ : MeasurableSet F₂) (δ : ℝ≥0∞) :
    ∃ G : Set (closeSites x₀ R → Time → ℕ × ℝ), MeasurableSet G ∧
      δ * X.law {ω | fieldBox x₀ R s l (field X ω) ∈ G} ≤
        fieldLaw X {p | fieldBox x₀ R s l p ∈ F₂} ∧
      ∀ᵐ ω ∂X.law, fieldBox x₀ R s l (field X ω) ∉ G →
        fieldLaw X {p | fieldBox x₀ w s l p ∈ F₁} ≤
          X.law {ω' | fieldBox x₀ w s l (swapped X (closeSites x₀ w) s (s+l) (ω,ω')) ∈ F₁ ∧
            fieldBox x₀ R s l (swapped X (closeSites x₀ w) s (s+l) (ω,ω')) ∉ F₂} + δ := by
  let Z := closeSites x₀ w
  let f := fun ω => fieldBox x₀ R s l (field X ω)
  have mf : Measurable f := (fieldBox_meas x₀ R s l).comp (given_field_meas X)
  let E : Set ((closeSites x₀ R → Time → ℕ × ℝ) × S) := {q | merge Z q.1 (f q.2) ∈ F₂}
  have mE : MeasurableSet E :=
    (merge_meas Z).comp (measurable_fst.prodMk (mf.comp measurable_snd)) m₂
  let K : (closeSites x₀ R → Time → ℕ × ℝ) → ℝ≥0∞ := fun u => X.law (Prod.mk u ⁻¹' E)
  have mK : Measurable K := measurable_measure_prodMk_left mE
  have mono := clocks_mono X
  have both : ∀ᵐ p ∂(X.law.prod X.law), fieldBox x₀ R s l (swapped X Z s (s+l) p) =
      merge Z (f p.1) (f p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae mono,
      Measure.quasiMeasurePreserving_snd.ae mono] with p h₁ h₂
    exact fieldBox_swapped X x₀ R s l h₁ h₂
  have near : ∀ᵐ p ∂(X.law.prod X.law), fieldBox x₀ w s l (swapped X Z s (s+l) p) =
      fieldBox x₀ w s l (field X p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae mono,
      Measure.quasiMeasurePreserving_snd.ae mono] with p h₁ h₂
    rw [fieldBox_swapped X x₀ w s l h₁ h₂, merge_self]
  refine ⟨{u | δ ≤ K u},measurableSet_le measurable_const mK,?_,?_⟩
  · calc δ * X.law {ω | δ ≤ K (f ω)} ≤ ∫⁻ ω, K (f ω) ∂X.law :=
          mul_meas_ge_le_lintegral (mK.comp mf) δ
      _ = (X.law.prod X.law) {p | merge Z (f p.1) (f p.2) ∈ F₂} := by
          have m : MeasurableSet {p : S × S | merge Z (f p.1) (f p.2) ∈ F₂} :=
            (merge_meas Z).comp ((mf.comp measurable_fst).prodMk (mf.comp measurable_snd)) m₂
          rw [Measure.prod_apply m]
          rfl
      _ = (X.law.prod X.law) (swapped X Z s (s+l) ⁻¹' {p | fieldBox x₀ R s l p ∈ F₂}) := by
          refine measure_congr ?_
          filter_upwards [both] with p hp
          change merge Z (f p.1) (f p.2) ∈ F₂ ↔ fieldBox x₀ R s l (swapped X Z s (s+l) p) ∈ F₂
          rw [hp]
      _ = _ := by
          rw [← swapped_law X Z (le_self_add : s ≤ s + l)]
          exact (Measure.map_apply (swapped_meas X Z s (s+l)) (fieldBox_meas x₀ R s l m₂)).symm
  · filter_upwards [Measure.ae_ae_of_ae_prod both, Measure.ae_ae_of_ae_prod near] with ω hb hn hG
    have hK : K (f ω) ≤ δ := (not_le.mp hG).le
    have e : fieldLaw X {p | fieldBox x₀ w s l p ∈ F₁} =
        X.law {ω' | fieldBox x₀ w s l (field X ω') ∈ F₁} :=
      Measure.map_apply (given_field_meas X) (fieldBox_meas x₀ w s l m₁)
    rw [e]
    refine le_trans ?_ (add_le_add le_rfl hK)
    refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [hb,hn] with ω' h₁ h₂ h
    by_cases k : merge Z (f ω) (f ω') ∈ F₂
    · exact Or.inr k
    · refine Or.inl ⟨?_,?_⟩
      · rw [h₂]; exact h
      · rw [h₁]; exact k

end TetrominoDeposition.Mix
