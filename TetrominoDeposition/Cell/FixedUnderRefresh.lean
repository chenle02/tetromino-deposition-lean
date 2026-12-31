/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.KeepSections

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

variable (hc : MarkedClocks α ρ frames flags)

lemma refresh_fixed {X : FilmL ρ} (hx : projectPiece hc t s X = X) :
    ∀ᵐ p : Film × Film ∂ρ.prod ρ, X (alternate t s p) = X p.1 := by
  have hf : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hi : Integrable (fun p : Film × Film =>
      (X p.1-X (alternate t s p))^2) (ρ.prod ρ) :=
    (((Lp.memLp X).comp_measurePreserving hf).sub
      (alternate_mem hc t s (Lp.memLp X))).integrable_sq
  have h := double_loss hc t s X
  simp [pieceLoss,hx] at h
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun _ => sq_nonneg _)) hi).mp h
  filter_upwards [he] with p hp
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hp)).symm

lemma fixed_comp {X Y : FilmL ρ} (hx : projectPiece hc t s X = X)
    {φ : ℝ → ℝ} (hy : ⇑Y =ᵐ[ρ] φ ∘ ⇑X) : projectPiece hc t s Y = Y := by
  have hf : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have h : ⇑Y ∘ alternate t s =ᵐ[ρ.prod ρ] ⇑Y ∘ Prod.fst := by
    filter_upwards [refresh_fixed hc hx,hf.quasiMeasurePreserving.ae hy,
      (refresh_mp hc t s).quasiMeasurePreserving.ae hy] with p hp ha hb
    exact hb.trans ((congrArg φ hp).trans ha.symm)
  apply Lp.ext
  refine (proj_ae hc t s Y).trans ((section_congr h).trans ?_)
  exact Eventually.of_forall fun f => by simp

end Chord

end TetrominoDeposition.Cell
