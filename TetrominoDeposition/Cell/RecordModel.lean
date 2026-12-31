/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.TerminalInput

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
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable {J : Ω → Film} {D : Ω → Catalogue} {B : Catalogue → ℝ} {X : FilmL ρ}
  {L : Film × Film → Film} {Z : Ω × Ω → ℝ}

structure RecordModel (P : Measure Ω) (ρ : Measure Film) (J : Ω → Film) (D : Ω → Catalogue)
    (B : Catalogue → ℝ) (X : FilmL ρ) : Prop where
  law : MeasurePreserving J P ρ
  records : ∀ᵐ ω ∂P, tape (J ω) = D ω
  value : ⇑X =ᵐ[ρ] B ∘ tape

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
lemma RecordModel.original (hp : RecordModel P ρ J D B X) : B ∘ D =ᵐ[P] ⇑X ∘ J := by
  filter_upwards [hp.records,hp.law.quasiMeasurePreserving.ae hp.value] with ω hd hx
  exact (congrArg B hd).symm.trans hx.symm

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
lemma RecordModel.score_law (hp : RecordModel P ρ J D B X) : IdentDistrib (B ∘ D) (⇑X) P ρ := by
  have h := ramp_pull hp.law (Lp.memLp X).aemeasurable
  exact (IdentDistrib.of_ae_eq h.aemeasurable_fst hp.original.symm).symm.trans h

omit [IsProbabilityMeasure ρ] in
lemma RecordModel.pull_pair (hp : RecordModel P ρ J D B X)
    (hl : MeasurePreserving L (ρ.prod ρ) ρ)
    {K : Catalogue → Catalogue → Catalogue}
    (he : ∀ f g : Film, tape (L (f,g)) = K (tape f) (tape g)) :
    (fun p : Ω × Ω => B (K (D p.1) (D p.2))) =ᵐ[P.prod P]
      (fun p => X (L (J p.1,J p.2))) := by
  have hf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have hg : MeasurePreserving Prod.snd (P.prod P) P := measurePreserving_snd
  have hh := hl.comp (hp.law.prod hp.law)
  filter_upwards [hf.quasiMeasurePreserving.ae hp.records,hg.quasiMeasurePreserving.ae hp.records,
    hh.quasiMeasurePreserving.ae hp.value] with p ha hb hc
  change tape (J p.1) = D p.1 at ha
  change tape (J p.2) = D p.2 at hb
  change X (L (J p.1,J p.2)) = B (tape (L (J p.1,J p.2))) at hc
  rw [hc,he,ha,hb]

end Chord

end TetrominoDeposition.Cell
