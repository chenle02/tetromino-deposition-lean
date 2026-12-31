/-
Le Chen. P:sh-chord A4a. ClipChange for marked anchor records. Book, Chapters 14 and 20.
Adapted from Cell/ReadOnFilm, RetainedModel, SlideModel, EffectChange, ClipExcess, ClipMoment.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.Slides

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (renewPiece childEffect freshEnergy slideRecord section_congr ramp_pull
  clippedChild excessMoments intervalReadMean pairing retained replacementDiff trimScore
  trim_integral)

namespace MarkReplace.Counting

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {μ : Measure Mark}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {J : Ω → Film} {Φ : Catalogue → ℝ} {X : FilmL ρ}
  {K : Catalogue → Catalogue → Catalogue} {L' : Film × Film → Film}
  (hc : Inputs μ ρ frames labels)

section ReadOnFilm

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

end ReadOnFilm

section RetainedModel

lemma RecordModel.read_mean (hp : RecordModel P ρ J D Φ X) (t s : Time) :
    RecordModel P ρ J D (intervalReadMean P D Φ t s) (projectPiece hc t s X) :=
  hp.revalue ((proj_ae hc t s X).trans
    (hp.film_read (refresh_mp hc t s) (K:=renewPiece t s) (renew_tape t s)).symm)

lemma RecordModel.keep (hp : RecordModel P ρ J D Φ X) (t h l d : Time) :
    RecordModel P ρ J D (retained P D Φ t (h+l+d) h l) (oneEffect hc t h l d X) := by
  let K := fun x y => renewPiece t (h+l+d) x (renewPiece h l y (resumeAt (t+h) x))
  have he := hp.film_read (preserveChild_mp hc t h l d) (K:=K) (fun _ _ => rfl)
  have ha := (keep_ae hc t h l d X).trans he.symm
  have hb := (hp.read_mean hc t (h+l+d)).value
  exact hp.revalue ((Lp.coeFn_sub (keepOne hc t h l d X)
    (projectPiece hc t (h+l+d) X)).trans (ha.sub hb))

omit [IsProbabilityMeasure P] in
lemma RecordModel.trim (hp : RecordModel P ρ J D Φ X) (B : ℝ) :
    RecordModel P ρ J D (trimScore B ∘ Φ) (trimL B X) :=
  hp.revalue ((trim_ae B X).trans (hp.value.mono fun _ h => congrArg (trimScore B) h))

lemma RecordModel.center (hp : RecordModel P ρ J D Φ X) (t h l d : Time) (B : ℝ) :
    RecordModel P ρ J D (clippedChild P D Φ t (h+l+d) h l B)
      (centeredChild hc t h l d B X) := by
  have hv := (hp.keep hc t h l d).trim B
  exact hp.revalue ((Lp.coeFn_sub _ _).trans
    (hv.value.sub (hv.read_mean hc t (h+l+d)).value))

end RetainedModel

section SlideModel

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

end SlideModel

section EffectChange

include hc in
lemma RecordModel.change_two (hp : RecordModel P ρ J D Φ X) (t s : Time) :
    MemLp (replacementDiff D Φ t s) 2 (P.prod P) := by
  have hf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have hr := refresh_mp hc t s
  have he := hp.pull_pair hr (K:=renewPiece t s) (renew_tape t s)
  exact (hp.mem.comp_measurePreserving hf).sub ((memLp_congr_ae he).mpr
    ((Lp.memLp X).comp_measurePreserving (hr.comp (hp.law.prod hp.law))))

lemma RecordModel.test_change {Y : FilmL ρ} {Ψ : Catalogue → ℝ}
    (hp : RecordModel P ρ J D Φ X) (hq : RecordModel P ρ J D Ψ Y)
    (hy : keepOne hc t h l d Y = Y) :
    (∫ p : Ω × Ω, Ψ (D p.1)*replacementDiff D Φ (t+h) l p ∂P.prod P) =
      inner ℝ Y (oneEffect hc t h l d X) := by
  have hf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have hi : Integrable (fun p : Ω × Ω =>
      Ψ (D p.1)*replacementDiff D Φ (t+h) l p) (P.prod P) :=
    (hq.mem.comp_measurePreserving hf).integrable_mul (hp.change_two hc _ _)
  have hr := refresh_mp hc (t+h) l
  have he := hp.pull_pair hr (K:=renewPiece (t+h) l) (renew_tape (t+h) l)
  have hm := ((memLp_congr_ae he).mpr
    ((Lp.memLp X).comp_measurePreserving (hr.comp (hp.law.prod hp.law)))).integrable one_le_two
  rw [effect_test hc hy,← hq.pair hp,← hq.pair (hp.read_mean hc (t+h) l),
    integral_prod _ hi]
  unfold pairing
  refine Eq.trans ?_ (integral_sub (hq.mem.integrable_mul hp.mem)
    (hq.mem.integrable_mul (hp.read_mean hc (t+h) l).mem))
  apply integral_congr_ae
  filter_upwards [hm.prod_right_ae] with ω hw
  rw [integral_const_mul]
  simp only [replacementDiff]
  rw [integral_sub (integrable_const _) hw]
  simp [intervalReadMean,mul_sub]

end EffectChange

section ClipExcess

lemma RecordModel.residual_cost (hp : RecordModel P ρ J D Φ X)
    (t h l d : Time) (hb : 0 ≤ B) :
    let U := oneEffect hc t h l d X
    let Y := replacementDiff D Φ (t+h) l
    ‖U-trimL B U‖^2 ≤ ∫ p in {p | B < |Y p|}, Y p^2 ∂P.prod P := by
  intro U Y
  have hu := hp.keep hc t h l d
  have hv := hu.subtract (hu.trim B)
  have hf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  let Ψ := retained P D Φ t (h+l+d) h l
  let R := Ψ-trimScore B ∘ Ψ
  have he : keepOne hc t h l d (U-trimL B U) = U-trimL B U := by
    rw [keep_sub,keep_trim hc (keep_effect hc t h l d X),keep_effect]
  have ht : (∫ p : Ω × Ω, R (D p.1)*Y p ∂P.prod P) =
      ∫ p : Ω × Ω, R (D p.1)*Ψ (D p.1) ∂P.prod P := by
    refine (hp.test_change hc hv he).trans ?_
    rw [integral_fun_fst (fun ω => R (D ω)*Ψ (D ω)),probReal_univ,one_smul]
    exact (hv.pair hu).symm
  have hh := trim_integral (hu.mem.comp_measurePreserving hf) (hp.change_two hc (t+h) l)
    hb (fun p => R (D p.1)) (hv.mem.comp_measurePreserving hf) (fun _ => rfl) ht
  rw [integral_fun_fst (fun ω => R (D ω)^2),probReal_univ,one_smul] at hh
  exact hv.square.symm.trans_le hh

end ClipExcess

section ClipMoment

lemma RecordModel.energy_cap (hp : RecordModel P ρ J D Φ X) (d : Time)
    (he : freshEnergy P D Φ (t+h) l ≤ D₀*π*B^2) :
    ‖oneEffect hc t h l d X‖^2 ≤ D₀*π*B^2 := by
  rw [hp.fresh hc] at he
  have hh := effect_cost hc t h l d X
  linarith only [he,hh,sq_nonneg ‖oneEffect hc t h l d X‖]

include hc in
lemma RecordModel.center_bounds (hp : RecordModel P ρ J D Φ X)
    (hs : h+l+d = s) (hb : 0 ≤ B)
    (he : excessMoments (P.prod P) (replacementDiff D Φ (t+h) l) B R π D₀ S)
    (hf : freshEnergy P D Φ (t+h) l ≤ D₀*π*B^2) :
    let U := childEffect P D Φ t s h l
    let Z := clippedChild P D Φ t s h l B ∘ D
    (∫ ω, (U ω-Z ω)^2 ∂P) ≤ D₀*R^(-(8000:ℝ))*S^2*π ∧
    (∫ ω, Z ω^2 ∂P) ≤ (∫ ω, U ω^2 ∂P) ∧ (∫ ω, U ω^2 ∂P) ≤ D₀*π*B^2 := by
  subst s
  intro U Z
  have hu := hp.keep hc t h l d
  have hz := hp.center hc t h l d B
  exact ⟨(hu.subtract hz).square.trans_le ((centered_cost hc t h l d B X).trans
    ((hp.residual_cost hc t h l d hb).trans he.2.1)),
    hz.square.trans_le ((centered_small hc t h l d hb X).trans_eq hu.square.symm),
    hu.square.trans_le (hp.energy_cap hc d hf)⟩

end ClipMoment

end MarkReplace.Counting

end TetrominoDeposition.Sh.Link
