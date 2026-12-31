/-
Le Chen. The gain comparison on a fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshExtensionDecay
public import TetrominoDeposition.Cell.LayerMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace FreshExtension

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Ω → ℝ} {X S U R θ A q ε t k m Z : ℝ}

def LossTail (P : Measure Ω) (F : Ω → ℝ) (U S R : ℝ) :=
  ∀ k : ℝ, start ≤ k → k ≤ R →
    ∃ E : Set Ω, NullMeasurableSet E P ∧ P.real E ≤ k^(-1000:ℝ) ∧
      ∀ᵐ ω ∂P, ω ∉ E → U-F ω ≤ 55*k*S

def capped (U S R z : ℝ) := min (55*R*S) (max 0 (U-z))

lemma layers (h : LossTail P F U S R) (hs : 0 < S)
    (ht : 55*start*S < t) :
    P.real {ω | t < capped U S R (F ω)} ≤ 1*(55*start*S)^2*t^(-2:ℝ) := by
  have h₁ : 1 ≤ start := by linarith only [start_large]
  have hp := zero_lt_one.trans_le h₁
  have ht' : 0 < t := lt_trans (by positivity) ht
  by_cases hm : t < 55*R*S
  · let k := t/(55*S)
    have hk : start ≤ k := (le_div_iff₀ (by positivity)).mpr (by linarith only [ht])
    have hk' : k ≤ R := (div_le_iff₀ (by positivity)).mpr (by linarith only [hm])
    obtain ⟨E,_,hb,hE⟩ := h k hk hk'
    have hz : 55*k*S = t := by unfold k; field_simp
    refine le_trans (b:=P.real E) (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) (hb.trans ?_)
    · filter_upwards [hE] with ω hω
      intro ho
      have hl := (lt_max_iff.mp (lt_min_iff.mp ho).2).resolve_left ht'.not_gt
      by_contra he
      exact hl.not_ge ((hω he).trans_eq hz)
    refine (Real.rpow_le_rpow_of_exponent_le (h₁.trans hk) (by norm_num :
      (-1000:ℝ) ≤ -2)).trans ?_
    rw [Real.rpow_neg (by positivity : 0 ≤ k),Real.rpow_neg ht'.le,
      Real.rpow_two,Real.rpow_two,one_mul]
    unfold k
    field_simp
    nlinarith
  · have he : {ω | t < capped U S R (F ω)} = ∅ :=
      eq_empty_of_forall_notMem fun _ hω => hm (lt_min_iff.mp hω).1
    rw [he,measureReal_empty]
    positivity

end FreshExtension

end TetrominoDeposition.Cell
