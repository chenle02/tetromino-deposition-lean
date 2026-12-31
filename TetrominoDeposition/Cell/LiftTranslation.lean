/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ProjectedLaw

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

lemma lift_translation {m : ℤ} (hc : MarkedClocks α ρ frames flags)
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

end Chord

end TetrominoDeposition.Cell
