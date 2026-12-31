/-
Le Chen. The same age law at n and 2n and two marginals of the split. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleAgesImages

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.Physical

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {data : LocalData Ω}
  {ν : Gaussian.Law} {row a : ℕ → Ω → Offers.Row} {ρ : ℕ → Measure Offers.Row}
  {M : ℕ → Measure MiddleSample} {F : ℕ → Measure FreshSample}

/-- Read the age-2n gain at index n and at index 2n before comparing laws. -/
lemma ages (hm : ∀ᶠ n : ℕ in atTop, HasLaw (localMiddle data (row n) n) (M n) (P.prod ν))
    (hf : ∀ᶠ n : ℕ in atTop, HasLaw (localFresh data (a n) n) (F n) (P.prod ν)) :
    Ages M F (ageLaw M) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hm
  filter_upwards [eventually_ge_atTop n₀, hf] with n hn hf
  have hm := hn₀ n hn
  have h₂ := physical_age (hn₀ (2 * n) (by omega))
  refine ⟨rfl, ?_, ?_⟩
  · have h := project_law hm (p := fun s => (s.2.1, s.2.2.2))
      (measurable_snd.fst.prodMk measurable_snd.snd.snd)
    refine h.map_eq.symm.trans ?_
    change (P.prod ν).map (fun w => (w.2, data.gain (2 * (n : Time)) 0 w)) = _
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h₂.map_eq
  · exact (project_law hf (p := fun s => (s.2.1, s.2.2))
      (measurable_snd.fst.prodMk measurable_snd.snd)).map_eq.symm.trans (physical_age hm).map_eq

/-- The original walk is the second coordinate of the physical product. -/
lemma walk_marginal [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n : ℕ}
    (hm : HasLaw (localMiddle data (row n) n) (M n) (P.prod ν)) :
    (M n).map (fun s => s.2.1) = ν := by
  refine (project_law hm (p := fun s => s.2.1) measurable_snd.fst).map_eq.symm.trans ?_
  change (P.prod ν).map Prod.snd = ν
  rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- The row paired with the walk in F has law ρ × ν. No independence
between the row and the gain is used. -/
lemma fresh_product [IsProbabilityMeasure ν] {n : ℕ}
    (ha : HasLaw (a n) (ρ n) P) (hf : HasLaw (localFresh data (a n) n) (F n) (P.prod ν)) :
    (F n).map (fun s => (s.1, s.2.1)) = (ρ n).prod ν := by
  refine (project_law hf (p := fun s => (s.1, s.2.1))
    (measurable_fst.prodMk measurable_snd.fst)).map_eq.symm.trans ?_
  have h := Measure.map_prod_map_of_aemeasurable P ν ha.aemeasurable
    (aemeasurable_id : AEMeasurable (id : Profile ℝ → Profile ℝ) ν)
  rw [ha.map_eq, Measure.map_id] at h
  exact h.symm

end TetrominoDeposition.Endgame.Triple.Physical
