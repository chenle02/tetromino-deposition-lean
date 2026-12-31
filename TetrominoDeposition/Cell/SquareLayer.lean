/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.FourthTail
public import TetrominoDeposition.Cell.SmallMass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {q π p t k r a b S C x y : ℝ}

lemma tail_on_set (ht : powerTail P X q π S) (hq : 8 ≤ q)
    (hk : 1 ≤ k) (hπ : 0 ≤ π) (hp : π*k^(-(q/2)) ≤ p) (hs : 0 < S) (A : Set Ω)
    (hl : (k*S)^2 < t) :
    (P.restrict A).real {ω | t < X ω ^ 2} ≤ p*((k*S)^2)^2*t^(-2:ℝ) := by
  have hc := mul_pos (zero_lt_one.trans_le hk) hs
  obtain ⟨ha,he,he'⟩ := fourth_change hc hl
  have hm := scale_tail ht hq hk hπ hp ha
  rw [he,he',← mul_assoc] at hm
  have hb : (P.restrict A).real {ω | t < X ω ^ 2} ≤ P.real {ω | t < X ω ^ 2} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
  refine hb.trans ((measureReal_mono ?_).trans hm)
  intro ω hw
  change t < X ω ^ 2 at hw
  have ht' := (sq_nonneg _).trans hl.le
  have h := (Real.sqrt_lt_sqrt ht' hw)
  rwa [Real.sqrt_sq_eq_abs] at h

lemma square_mass (ht : powerTail P X q π S) (hq : 8 ≤ q) (hπ : 0 < π) (hs : 0 < S)
    (hx : AEMeasurable X P) (A : Set Ω) (ha : 0 < P.real A) :
    IntegrableOn (fun ω => X ω ^ 2) A P ∧
      (∫ ω in A, X ω ^ 2 ∂P) ≤ 2*S^2*effectiveMass π q (P.real A) := by
  obtain ⟨k,hk,hp,he⟩ := choose_factor hπ ha hq
  have hc := mul_pos (zero_lt_one.trans_le hk) hs
  have hh := layer_moment ((hx.pow_const 2).restrict) (fun ω => sq_nonneg (X ω))
    (measureReal_restrict_apply_univ (μ:=P) A).le (pow_pos hc 2)
    (fun _ hl => tail_on_set ht hq hk hπ.le hp hs A hl)
  refine ⟨hh.1,hh.2.trans_eq ?_⟩
  rw [← he]
  ring

end Chord

end TetrominoDeposition.Cell
