/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SlideEvents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {c ν a w x y : ℝ} {r v : Time} {o p q z : ℤ} {e : Mark}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

lemma fire_wind (hc : MarkedClocks α ρ frames flags) (v : SlideList) :
    ∀ᵐ f ∂ρ, ∀ r : Time, 0 < r → ∀ (z : ℤ) (e : Mark),
      fired (windFilm v f) (z+kickAt v r) r e ↔ fired f z r e := by
  induction v with
  | nil => exact Eventually.of_forall fun f r _ z e => by rw [windFilm,kickAt,add_zero]
  | cons a v ih =>
    obtain ⟨t,s,p⟩ := a
    have hm := (slide_mp hc t s p).quasiMeasurePreserving
    filter_upwards [regular_ae hc.1,hm.ae (regular_ae hc.1),hm.ae ih] with f hf hg he
    intro r hr z e
    rw [windFilm,kickAt,← add_assoc,he r hr,fire_slide hf hg hr]

lemma quiet_set (hc : MarkedClocks α ρ frames flags) (K : Finset Time) :
    ∀ᵐ f ∂ρ, ∀ r ∈ K, ∀ z : ℤ, ¬ring (frames f) z r := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | @insert a K _ ih =>
    have h : ∀ᵐ f ∂ρ, ∀ z, ¬ring (frames f) z a :=
      ae_all_iff.mpr fun i => quiet_at hc.1 i a
    filter_upwards [ih,h] with f hf ha
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ha
    exact hf r hr

end Chord

end TetrominoDeposition.Cell
