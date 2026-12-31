/-
Le Chen. P:sh-chord A3, Chapter 20. Lift the common comparison variable to the prescribed
triple product. Adapted from Cell/ProjectedLaw and LiftTranslation.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Extension

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (recordScore slideRecord WithinCost within_score)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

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
lemma equal_projection (hc : Inputs μ ρ frames labels)
    {J : Ω → Film} (hj : MeasurePreserving J P ρ)
    {D : Ω → Catalogue} (hd : ∀ᵐ ω ∂P, tape (J ω) = D ω) (T : Time) (w : ℝ) :
    IdentDistrib (recordScore T w ∘ D) (filmScore T w) P ρ := by
  have hh := film_law_of_mp hj (film_score_ae hc T w)
  refine (IdentDistrib.of_ae_eq hh.aemeasurable_fst ?_).symm.trans hh
  exact hd.mono fun _ hω => congrArg (recordScore T w) hω

omit [IsProbabilityMeasure P] in
lemma translate_projection (hc : Inputs μ ρ frames labels)
    {J : Ω → Film} (hj : MeasurePreserving J P ρ)
    {D : Ω → Catalogue} (hd : ∀ᵐ ω ∂P, tape (J ω) = D ω)
    (t s T : Time) (w : ℝ) (k : ℤ) :
    IdentDistrib (recordScore T w ∘ slideRecord t s k ∘ D) (recordScore T w ∘ D) P P := by
  refine IdentDistrib.trans (equal_projection hc ((slide_mp hc t s k).comp hj) ?_ T w)
    (equal_projection hc hj hd T w).symm
  filter_upwards [hd] with ω hω
  rw [comp_apply,slide_eq,hω]
  rfl

lemma lift_translation {m : ℤ} (hc : Inputs μ ρ frames labels)
    {J : Ω → Film} (hj : MeasurePreserving J P ρ)
    {D : Ω → Catalogue} (hd : ∀ᵐ ω ∂P, tape (J ω) = D ω)
    (h₁ : WithinCost (ρ.prod (ρ.prod ρ)) Y (translatedTest t s d T k m w c)) :
    let F := recordScore T w ∘ D
    let G := recordScore T w ∘ slideRecord t s k ∘ D
    let Q := P.prod (P.prod P)
    IdentDistrib G F P P ∧
      ∃ F' : Ω × Ω × Ω → ℝ, IdentDistrib F' F Q P ∧
        Q.real {ω | F' ω+c < max (F ω.1) (G ω.1)} ≤ Y := by
  intro F G Q
  have hp : MeasurePreserving Prod.fst Q P := measurePreserving_fst
  have he := hj.prod (hj.prod hj)
  have ha := (late_mp hc (d+d)).comp ((expand_mp hc t s d m).comp he)
  refine ⟨translate_projection hc hj hd _ _ _ _ _,_,
    (film_law_of_mp ha (film_score_ae hc T w)).trans (equal_projection hc hj hd T w).symm,?_⟩
  rw [← within_score]
  apply (h₁.pull he).mp
  filter_upwards [hp.quasiMeasurePreserving.ae hd] with p hw
  change tape (J p.1) = D p.1 at hw
  change max (filmScore T w (J p.1)) (filmScore T w (slide t s k (J p.1))) ≤ _ →
    max (F p.1) (G p.1) ≤ _
  unfold F G
  simp only [Function.comp_apply,← hw,filmScore,slide_eq]
  exact id

end TetrominoDeposition.Sh.Link.MarkReplace
