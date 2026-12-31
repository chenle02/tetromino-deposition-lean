/-
Le Chen. P:sh-chord A4a. Transport for marked anchor records. Book, Chapters 14 and 20.
Adapted from Cell/ProjectedLaw, TerminalInput, RecordModel, AverageTransport, SquareTransport.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.Energy

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (renewPiece recordScore pieceMean pieceEnergy childEffect section_congr
  ramp_pull)

namespace MarkReplace.Counting

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {μ : Measure Mark}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

section TerminalInput

variable (hc : Inputs μ ρ frames labels)

lemma score_by_prefix (hf : readyFilm f) (hg : readyFilm g)
    (he : early T f = early T g) (w : ℝ) : filmScore T w f = filmScore T w g := by
  have read (v : Film) (hv : readyFilm v) :
      (readScores (tape (early T v)) 0 (initialWindow T) .output w).1 = filmScore T w v :=
    congrArg (fun Z : History T => (Z 0 ⟨initialWindow T,le_rfl⟩ .output w).1)
      (past_read hv.1 hv.2 (labels v) T)
  rw [← read f hf, ← read g hg, he]

include hc in
lemma terminal_read {Φ : ℝ → ℝ} {X : FilmL ρ} (hX : ⇑X =ᵐ[ρ] Φ ∘ filmScore T w) :
    (fun p : Film × Film => X (refresh 0 T p.1 p.2)) =ᵐ[ρ.prod ρ]
      (fun p => X p.2) := by
  have hp : MeasurePreserving Prod.snd (ρ.prod ρ) ρ := measurePreserving_snd
  have hr := (refresh_mp hc 0 T).quasiMeasurePreserving
  have h := hX.and (film_ready hc)
  filter_upwards [hp.quasiMeasurePreserving.ae h,hr.ae h] with p h₁ h₂
  have he : early T (refresh 0 T p.1 p.2) = early T p.2 := by
    simpa only [excerpt,late_zero] using refresh_middle 0 T p.1 p.2
  exact h₂.1.trans ((congrArg Φ (score_by_prefix h₂.2 h₁.2 he w)).trans h₁.1.symm)

lemma terminal_cost {Φ : ℝ → ℝ} {X : FilmL ρ} (hX : ⇑X =ᵐ[ρ] Φ ∘ filmScore T w) :
    variance (⇑X) ρ = pieceLoss hc 0 T X := by
  have h := (proj_ae hc 0 T X).trans (section_congr (terminal_read hc hX))
  rw [variance_eq_integral (Lp.memLp X).aemeasurable,pieceLoss,film_square]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub X (projectPiece hc 0 T X),h] with f hf he
  rw [hf,Pi.sub_apply,he]

omit [IsProbabilityMeasure P] in
lemma equal_projection (hc : Inputs μ ρ frames labels)
    {J : Ω → Film} (hj : MeasurePreserving J P ρ)
    {D : Ω → Catalogue} (hd : ∀ᵐ ω ∂P, tape (J ω) = D ω) (T : Time) (w : ℝ) :
    IdentDistrib (recordScore T w ∘ D) (filmScore T w) P ρ := by
  have hh := ramp_pull hj (film_score_ae hc T w)
  refine (IdentDistrib.of_ae_eq hh.aemeasurable_fst ?_).symm.trans hh
  exact hd.mono fun _ hω => congrArg (recordScore T w) hω

end TerminalInput

section RecordModel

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

end RecordModel

section AverageTransport

variable {J : Ω → Film} {D : Ω → Catalogue} {B : Catalogue → ℝ} {X : FilmL ρ}
  {L : Film × Film → Film} {Z : Ω × Ω → ℝ}

variable (hc : Inputs μ ρ frames labels)

lemma pull_section (hj : MeasurePreserving J P ρ)
    (hl : MeasurePreserving L (ρ.prod ρ) ρ)
    (he : Z =ᵐ[P.prod P] fun p => X (L (J p.1,J p.2))) :
    (fun ω => ∫ ω', Z (ω,ω') ∂P) =ᵐ[P]
      (fun ω => ∫ g, X (L (J ω,g)) ∂ρ) := by
  have hi : Integrable (fun p => X (L p)) (ρ.prod ρ) :=
    ((Lp.memLp X).comp_measurePreserving hl).integrable one_le_two
  refine (section_congr he).trans ?_
  filter_upwards [hj.quasiMeasurePreserving.ae hi.prod_right_ae] with ω hw
  exact (ramp_pull hj (F:=fun g => X (L (J ω,g))) hw.aemeasurable).integral_eq

lemma RecordModel.piece (hp : RecordModel P ρ J D B X) (t s : Time) :
    pieceMean P D B t s =ᵐ[P] ⇑(projectPiece hc t s X) ∘ J := by
  have hm := refresh_mp hc t s
  have hh := hp.pull_pair hm (K:=renewPiece t s) (renew_tape t s)
  exact (pull_section hp.law hm hh).trans
    (hp.law.quasiMeasurePreserving.ae (proj_ae hc t s X).symm)

lemma RecordModel.child (hp : RecordModel P ρ J D B X) (t h l d : Time) :
    childEffect P D B t (h+l+d) h l =ᵐ[P] ⇑(oneEffect hc t h l d X) ∘ J := by
  let K := fun x y => renewPiece t (h+l+d) x (renewPiece h l y (resumeAt (t+h) x))
  have hm := preserveChild_mp hc t h l d
  have hh := hp.pull_pair hm (K:=K) (fun _ _ => rfl)
  have ha := (pull_section hp.law hm hh).trans
    (hp.law.quasiMeasurePreserving.ae (keep_ae hc t h l d X).symm)
  have hb := hp.piece hc t (h+l+d)
  have he := Lp.coeFn_sub (keepOne hc t h l d X) (projectPiece hc t (h+l+d) X)
  filter_upwards [ha,hb,hp.law.quasiMeasurePreserving.ae he] with ω hx hy hz
  exact (congrArg₂ (· - ·) hx hy).trans hz.symm

end AverageTransport

section SquareTransport

variable {J : Ω → Film} {D : Ω → Catalogue} {B : Catalogue → ℝ} {X : FilmL ρ}
  {L : Film × Film → Film} {Z : Ω × Ω → ℝ}

variable (hc : Inputs μ ρ frames labels)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
lemma transfer_sq {U : Ω → ℝ} (hj : MeasurePreserving J P ρ)
    (hu : U =ᵐ[P] ⇑X ∘ J) : (∫ ω, (U ω)^2 ∂P) = ‖X‖^2 := by
  rw [film_square]
  have hp := ramp_pull hj (Lp.memLp X).integrable_sq.aemeasurable
  exact (integral_congr_ae (hu.mono fun ω hw => congrArg (· ^ 2) hw)).trans hp.integral_eq

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
lemma transfer_inner {U V : Ω → ℝ} {X' : FilmL ρ} (hj : MeasurePreserving J P ρ)
    (hu : U =ᵐ[P] ⇑X ∘ J) (hv : V =ᵐ[P] ⇑X' ∘ J) :
    (∫ ω, U ω * V ω ∂P) = inner ℝ X X' := by
  rw [film_inner]
  have hi : Integrable (fun f => X f*X' f) ρ :=
    (Lp.memLp X).integrable_mul (Lp.memLp X')
  refine Eq.trans ?_ (ramp_pull hj hi.aemeasurable).integral_eq
  exact integral_congr_ae (hu.mul hv)

lemma RecordModel.loss (hp : RecordModel P ρ J D B X) (t s : Time) :
    (∫ ω, (B (D ω)-pieceMean P D B t s ω)^2 ∂P) = pieceLoss hc t s X := by
  refine transfer_sq (X:=X-projectPiece hc t s X) hp.law ?_
  exact (hp.original.sub (hp.piece hc t s)).trans
    (hp.law.quasiMeasurePreserving.ae (Lp.coeFn_sub X (projectPiece hc t s X)).symm)

lemma RecordModel.full_loss (hp : RecordModel P ρ J D B X) (s : Time) (j : ℕ) :
    pieceEnergy P D B s j = fineLoss hc 0 s j X := by
  unfold pieceEnergy fineLoss
  simp only [zero_add]
  exact Finset.sum_congr rfl fun i _ => hp.loss hc ((i:Time)*s) s

end SquareTransport

end MarkReplace.Counting

end TetrominoDeposition.Sh.Link
