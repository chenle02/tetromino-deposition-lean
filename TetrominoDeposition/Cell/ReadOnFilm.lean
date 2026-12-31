/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FamilyEstimate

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

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
lemma RecordModel.revalue {Y : FilmL ρ} {Ψ : Catalogue → ℝ}
    (hp : RecordModel P ρ J D Φ X) (hy : ⇑Y =ᵐ[ρ] Ψ ∘ tape) :
    RecordModel P ρ J D Ψ Y := ⟨hp.law,hp.records,hy⟩

lemma RecordModel.film_read (hp : RecordModel P ρ J D Φ X)
    (hl : MeasurePreserving L' (ρ.prod ρ) ρ)
    (he : ∀ f g : Film, tape (L' (f,g)) = K (tape f) (tape g)) :
    (fun f => ∫ ω, Φ (K (tape f) (D ω)) ∂P) =ᵐ[ρ]
      (fun f => ∫ g, X (L' (f,g)) ∂ρ) := by
  have ha : MeasurePreserving Prod.snd (ρ.prod P) P := measurePreserving_snd
  have hb := hl.comp ((MeasurePreserving.id ρ).prod hp.law)
  have hu : (fun p : Film × Ω => Φ (K (tape p.1) (D p.2))) =ᵐ[ρ.prod P]
      fun p => X (L' (p.1,J p.2)) := by
    filter_upwards [ha.quasiMeasurePreserving.ae hp.records,
      hb.quasiMeasurePreserving.ae hp.value] with p he' hx
    change tape (J p.2) = D p.2 at he'
    change X (L' (p.1,J p.2)) = Φ (tape (L' (p.1,J p.2))) at hx
    rw [hx,he,he']
  have hi : Integrable (fun p => X (L' p)) (ρ.prod ρ) :=
    ((Lp.memLp X).comp_measurePreserving hl).integrable one_le_two
  refine (section_congr hu).trans ?_
  filter_upwards [hi.prod_right_ae] with f hf
  exact (ramp_pull hp.law (F:=fun g => X (L' (f,g))) hf.aemeasurable).integral_eq

end Chord

end TetrominoDeposition.Cell
