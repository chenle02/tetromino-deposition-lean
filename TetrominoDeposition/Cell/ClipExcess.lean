/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.TrimIntegrated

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

end Chord

end TetrominoDeposition.Cell
