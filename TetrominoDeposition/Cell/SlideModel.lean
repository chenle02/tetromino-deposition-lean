/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RetainedModel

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
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {J : Ω → Film} {Φ : Catalogue → ℝ} {X : FilmL ρ}
  {K : Catalogue → Catalogue → Catalogue} {L' : Film × Film → Film}
  (hc : MarkedClocks α ρ frames flags)

omit [IsProbabilityMeasure P] in
lemma RecordModel.shifted (hp : RecordModel P ρ J D Φ X) (t s : Time) (a : ℤ) :
    RecordModel P ρ J D (Φ ∘ slideRecord t s a) (translateL hc t s a X) := by
  refine hp.revalue ((translate_ae hc t s a X).trans ?_)
  filter_upwards [(slide_mp hc t s a).quasiMeasurePreserving.ae hp.value] with f hf
  change X (slide t s a f) = Φ (tape (slide t s a f)) at hf
  rw [slide_eq] at hf
  exact hf

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
lemma RecordModel.mem (hp : RecordModel P ρ J D Φ X) :
    MemLp (Φ ∘ D) 2 P := hp.score_law.symm.memLp_snd (Lp.memLp _)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
lemma RecordModel.subtract {Y : FilmL ρ} {Ψ : Catalogue → ℝ}
    (hp : RecordModel P ρ J D Φ X) (hq : RecordModel P ρ J D Ψ Y) :
    RecordModel P ρ J D (Φ-Ψ) (X-Y) :=
  hp.revalue ((Lp.coeFn_sub X Y).trans (hp.value.sub hq.value))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
lemma RecordModel.pair {Y : FilmL ρ} {Ψ : Catalogue → ℝ}
    (hp : RecordModel P ρ J D Φ X) (hq : RecordModel P ρ J D Ψ Y) :
    pairing P (Φ ∘ D) (Ψ ∘ D) = inner ℝ X Y :=
  transfer_inner hp.law hp.original hq.original

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
lemma RecordModel.square (hp : RecordModel P ρ J D Φ X) :
    (∫ ω, Φ (D ω)^2 ∂P) = ‖X‖^2 := transfer_sq hp.law hp.original

end Chord

end TetrominoDeposition.Cell
