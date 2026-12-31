/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.CompareExtension

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
lemma film_law_of_mp {J : Ω → Film} (hj : MeasurePreserving J P ρ)
    {X : Film → ℝ} (hm : AEMeasurable X ρ) :
    IdentDistrib (X ∘ J) X P ρ := by
  refine ⟨hm.comp_quasiMeasurePreserving hj.quasiMeasurePreserving,hm,?_⟩
  have he := hj.map_eq
  have h := hm
  rw [← he] at h
  rw [← AEMeasurable.map_map_of_aemeasurable h hj.measurable.aemeasurable,he]

omit [IsProbabilityMeasure P] in
lemma equal_projection (hc : MarkedClocks α ρ frames flags)
    {J : Ω → Film} (hj : MeasurePreserving J P ρ)
    {D : Ω → Catalogue} (hd : ∀ᵐ ω ∂P, tape (J ω) = D ω) (T : Time) (w : ℝ) :
    IdentDistrib (recordScore T w ∘ D) (filmScore T w) P ρ := by
  have hh := film_law_of_mp hj (film_score_ae hc T w)
  refine (IdentDistrib.of_ae_eq hh.aemeasurable_fst ?_).symm.trans hh
  exact hd.mono fun _ hω => congrArg (recordScore T w) hω

omit [IsProbabilityMeasure P] in
lemma translate_projection (hc : MarkedClocks α ρ frames flags)
    {J : Ω → Film} (hj : MeasurePreserving J P ρ)
    {D : Ω → Catalogue} (hd : ∀ᵐ ω ∂P, tape (J ω) = D ω)
    (t s T : Time) (w : ℝ) (k : ℤ) :
    IdentDistrib (recordScore T w ∘ slideRecord t s k ∘ D) (recordScore T w ∘ D) P P := by
  refine IdentDistrib.trans (equal_projection hc ((slide_mp hc t s k).comp hj) ?_ T w)
    (equal_projection hc hj hd T w).symm
  filter_upwards [hd] with ω hω
  rw [comp_apply,slide_eq,hω]
  rfl

end Chord

end TetrominoDeposition.Cell
