/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ClipExcess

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

end Chord

end TetrominoDeposition.Cell
