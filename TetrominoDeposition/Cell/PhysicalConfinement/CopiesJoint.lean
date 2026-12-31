/-
Le Chen. The moving-row splice preserves the law and separates strip readers. Book, Chapter 16
(E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.CopiesRows
public import TetrominoDeposition.Cell.MakeSlides
public import TetrominoDeposition.Cell.FilmSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma indep_pull_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → Film} (hf : MeasurePreserving f P ρ) {F G : Film → ℝ}
    (hF : Measurable F) (hG : Measurable G) :
    IndepFun (F ∘ f) (G ∘ f) P ↔ IndepFun F G ρ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hF.comp hf.measurable).aemeasurable
    (hG.comp hf.measurable).aemeasurable,
    indepFun_iff_map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable]
  change P.map ((fun x => (F x,G x)) ∘ f) = _ ↔ _
  rw [← Measure.map_map (hF.prodMk hG) hf.measurable, ← Measure.map_map hF hf.measurable,
    ← Measure.map_map hG hf.measurable, hf.map_eq]

def readsOn (t : Time) (z b ζ : ℝ) (F : Film → ℝ) :=
  ∀ f g, good (frames f) → good (frames g) →
    sameExterior t (excluded t z b ζ) (readBits f) (readBits g) → F f = F g

lemma strip_independent (hc : MarkedClocks α ρ frames flags)
    {t : Time} {z b ζ : ℝ} {k : ℤ}
    (ht : 0 < (t : ℝ)) (hw : 1 < ζ * b ^ 2) (hk : 9 * ζ * b ^ 2 ≤ (k : ℝ))
    {F G : Film → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hf : readsOn t z b ζ F) (hg : readsOn t (z+k) b ζ G) :
    IndepFun F G ρ := by
  obtain ⟨v,K,_,hv⟩ := moving_plan t (-z - b ^ 2) (b ^ 2 / (t : ℝ))
  let U := windFilm (undoSlides v)
  let H := spliceRows (keepRows b ζ)
  have htape : MeasurePreserving tape ρ (ρ.map tape) := ⟨tape_meas,rfl⟩
  have : IsProbabilityMeasure (ρ.map tape) :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hH : MeasurePreserving H (ρ.prod ρ) ρ :=
    spliceRows_mp htape (film_rows_indep hc) _
  have hU : MeasurePreserving U ρ ρ := winds_mp hc _
  have h1 : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have h2 : MeasurePreserving Prod.snd (ρ.prod ρ) ρ := measurePreserving_snd
  have ha := StripAgreement.aligned_ae hc hv
  have hr := hU.quasiMeasurePreserving.ae (film_ready hc)
  have he : ∀ᵐ p ∂ρ.prod ρ, F (U (H p)) = F (U p.1) ∧ G (U (H p)) = G (U p.2) := by
    filter_upwards [hH.quasiMeasurePreserving.ae ha, h1.quasiMeasurePreserving.ae ha,
      h2.quasiMeasurePreserving.ae ha, hH.quasiMeasurePreserving.ae hr,
      h1.quasiMeasurePreserving.ae hr, h2.quasiMeasurePreserving.ae hr]
      with p ha₀ ha₁ ha₂ hr₀ hr₁ hr₂
    obtain ⟨he₁,he₂⟩ := separated_rows ht hw hk p ha₀ ha₁ ha₂
    exact ⟨hf _ _ hr₀.1 hr₁.1 he₁, hg _ _ hr₀.1 hr₂.1 he₂⟩
  apply (indep_pull_iff (hU.comp hH) hF hG).mp
  have hi : IndepFun (fun p : Film × Film => F (U p.1))
      (fun p => G (U p.2)) (ρ.prod ρ) :=
    indepFun_prod (hF.comp hU.measurable) (hG.comp hU.measurable)
  exact hi.congr (he.mono fun _ h => h.1.symm) (he.mono fun _ h => h.2.symm)

end TetrominoDeposition.Cell.PhysicalConfinement
