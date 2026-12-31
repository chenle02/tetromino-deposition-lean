/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshPair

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

variable (hc : MarkedClocks α ρ frames flags)

lemma score_by_prefix (hf : readyFilm f) (hg : readyFilm g)
    (he : early T f = early T g) (w : ℝ) : filmScore T w f = filmScore T w g := by
  obtain ⟨i,hi⟩ := cross_start hf T w
  obtain ⟨j,hj⟩ := cross_start hg T w
  rw [he] at hi
  rw [← he] at hj
  exact le_antisymm (cross_score hg hi) (cross_score hf hj)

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

end Chord

end TetrominoDeposition.Cell
