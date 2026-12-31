/-
Le Chen. The law of one step: the safe step has the moments of the chosen step, under the
catalogue law and an independent coin. Book, Chapter 15 and E:fixed-two-choices.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.SafeStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {F : Catalogue × ℝ → ℤ × ℤ} {s : Time}

/-- The map reading the catalogue and the k-th coin on the enlarged space. -/
abbrev readStep (N : Ω → Counts) (M : Ω → Bits) (k : ℕ) (p : Ω × (ℕ → ℝ)) :
    Catalogue × ℝ := (catOf N M p.1, p.2 k)

/-- If F's certificate holds almost surely on the enlarged space (as
`Ring.Join.Directions` provides), then the safe step equals F almost surely
under the catalogue law and an independent coin. -/
lemma safeStep_ae_eq (hm : MarkedClocks α P N M) (hF : Measurable F) (k : ℕ)
    (hD : ∀ᵐ p ∂(P.prod coins),
      (F (readStep N M k p)).2 ∈ weightsAt (N p.1) (marks (M p.1)) 0 s (F (readStep N M k p)).1 0) :
    ∀ᵐ q ∂((catLaw P N M).prod coinLaw), safeStep F s q = F q := by
  have hq := cat_coin_preserving hm k
  have hS : MeasurableSet {q : Catalogue × ℝ | safeStep F s q = F q} :=
    measurableSet_eq_fun (safeStep_meas hF) hF
  have hgood : ∀ᵐ p ∂(P.prod coins), good (N p.1) :=
    Measure.quasiMeasurePreserving_fst.ae (depth_and_good (P := P) (N := N) hm.1).2
  have hpull : ∀ᵐ p ∂(P.prod coins), readStep N M k p ∈ {q | safeStep F s q = F q} := by
    filter_upwards [hD, hgood] with p hp hn
    exact safeStep_eq (readStep N M k p) hn hp
  rw [ae_iff] at hpull ⊢
  have e : {p : Ω × (ℕ → ℝ) | ¬ readStep N M k p ∈ {q | safeStep F s q = F q}} =
      (fun p => readStep N M k p) ⁻¹' {q | safeStep F s q = F q}ᶜ := rfl
  rw [e, hq.measure_preimage hS.compl.nullMeasurableSet] at hpull
  exact hpull

/-- Moments of the safe step under the catalogue law equal the moments of
the chosen step read on the enlarged space. -/
lemma safeStep_moment (hm : MarkedClocks α P N M) (hF : Measurable F) (k : ℕ)
    (hD : ∀ᵐ p ∂(P.prod coins),
      (F (readStep N M k p)).2 ∈ weightsAt (N p.1) (marks (M p.1)) 0 s (F (readStep N M k p)).1 0)
    (φ : ℤ × ℤ → ℝ) :
    (Integrable (fun q => φ (safeStep F s q)) ((catLaw P N M).prod coinLaw) ↔
      Integrable (fun p => φ (F (readStep N M k p))) (P.prod coins)) ∧
    (∫ q, φ (safeStep F s q) ∂((catLaw P N M).prod coinLaw)) =
      ∫ p, φ (F (readStep N M k p)) ∂(P.prod coins) := by
  have hq := cat_coin_preserving hm k
  have hφ : Measurable φ := measurable_of_countable φ
  have hae := safeStep_ae_eq hm hF k hD
  have hcongr : (fun q => φ (safeStep F s q)) =ᵐ[(catLaw P N M).prod coinLaw]
      fun q => φ (F q) := hae.mono fun q h => by simp only [h]
  have hFm : Measurable (fun q : Catalogue × ℝ => φ (F q)) := hφ.comp hF
  refine ⟨?_, ?_⟩
  · rw [integrable_congr hcongr]
    exact (hq.integrable_comp hFm.aestronglyMeasurable).symm
  · rw [integral_congr_ae hcongr]
    have h := integral_map (μ := P.prod coins) hq.measurable.aemeasurable (f := fun q => φ (F q))
      (by rw [hq.map_eq]; exact hFm.aestronglyMeasurable)
    rw [hq.map_eq] at h
    exact h

end TetrominoDeposition.Cell.TwoProfiles
