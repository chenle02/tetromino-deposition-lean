/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TripleGain
public import Mathlib.MeasureTheory.Integral.Prod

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
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma ramp_pull {J : Ω' → Ω} (hj : MeasurePreserving J Q P)
    (hf : AEMeasurable F P) : IdentDistrib (F ∘ J) F Q P := by
  refine ⟨hf.comp_quasiMeasurePreserving hj.quasiMeasurePreserving,hf,?_⟩
  have h := hf
  rw [← hj.map_eq] at h
  rw [← AEMeasurable.map_map_of_aemeasurable h hj.measurable.aemeasurable,hj.map_eq]

variable {J : Ω' → Ω} {F' : Ω' → ℝ}

omit [IsProbabilityMeasure P] in
lemma lifted_gain (hs : Selection P F b m z q r S) (hg : IdentDistrib G F P P)
    (hj : MeasurePreserving J Q P) (hu : IdentDistrib F' F Q P)
    (hR : 1 ≤ R) (hZ : 0 ≤ Z)
    (he : Q.real {ω | F' ω+Z < max (F (J ω)) (G (J ω))} ≤ R^(-(10500:ℝ))*r^(-q)) :
    let Φ := rampTail b m z q
    (∫ ω, max (Φ (F ω)) (Φ (G ω)) ∂P)-(∫ ω, Φ (F ω) ∂P) ≤
      3*Real.exp 8*r^(-q)*Z + 75*R^(-(8000:ℝ))*S*r^(-q) := by
  intro Φ
  have hf := ramp_pull hj hs.source.meas
  have hg' := ramp_pull hj hg.aemeasurable_fst
  have hm := hf.aemeasurable_fst.max hg'.aemeasurable_fst
  have hn : NullMeasurableSet {ω | F' ω+Z < max (F (J ω)) (G (J ω))} Q :=
    nullMeasurableSet_lt (hu.aemeasurable_fst.add aemeasurable_const) hm
  have h₁ := he.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
    hR (by norm_num : -(10500:ℝ) ≤ -10000)) hs.price.le)
  have hc := triple_gain (hs.rare hf) (hs.rare (hg'.trans hg)) (hs.rare hu) hR
    hs.price hs.order hs.scale hZ hn h₁
    (fun ω h => ramp_compare b m z q hZ (le_of_not_gt h))
  have hΦ := ramp_meas b m z q
  have h₂ := ramp_pull hj ((hΦ.comp_aemeasurable hs.source.meas).max
    (hΦ.comp_aemeasurable hg.aemeasurable_fst))
  exact (congrArg₂ (· - ·) h₂.integral_eq.symm (hu.comp hΦ).integral_eq.symm).trans_le hc

end Chord

end TetrominoDeposition.Cell
