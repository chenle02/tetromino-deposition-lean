/-
Le Chen. The three stationary estimates on the flat horizon. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FlatTerminal
public import TetrominoDeposition.Ages.StationaryGradient
public import TetrominoDeposition.Ages.StationaryCurrent
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

variable {ν : Measure (Profile ℝ)} {ω : Ω} {i : ℤ} {q : ℝ}

def currentFactor (k K : ℝ) := 2*tailMomentConstant k (3*K)*(1+5*(2+K))*K

lemma currentFactor_pos (k : ℝ) (hK : 0 < K) : 0 < currentFactor k K := by
  have hm := tailMomentConstant_pos k (3*K)
  unfold currentFactor
  positivity

lemma stationary_through (h : LineInput.{v}) (hk : X.KernelInput)
    (hs : X.ScoreBounds a c C) (hg : X.GradientInput a H) (ha : 0 < a)
    (hc : 0 < k) (hK : 0 < K) (hh : X.Horizons a (1/8) cap k K)
    (hl : X.FlatLimit ν) (hv : X.Invariant ν) (ht : 1 ≤ t) :
    let B := X.envelope 0 (1/8) t
    let l := X.slope 0 (1/8) cap t
    (∀ i : ℤ, (∫ P, |P i| ∂ν) ≤ (2+K)*(B+|(i:ℝ)| * l)) ∧
    (∀ p ∈ Icc 0 t, (∫ z, |X.current p 0 z| ∂ν.prod X.law) ≤ currentFactor k K*B) ∧
    (∫ z, X.freshError t z ∂ν.prod X.law) ≤ K*l := by
  have hu : |(0:ℝ)| ≤ a := by simpa only [abs_zero] using ha.le
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨l,D,h₁,hD,hlo,hd,hd',_,htail,_⟩ := flat_terminal hs ha hh ht
  have he := stationary_gradient h hk hg ha hl hv ht'.le
    (fun r hr => (((hh 0 hu).1 t ht).2.2.2.2 r hr).2)
  have hf := le_envelope (θ := 1/8) hs hu (right_mem_Icc.mpr ht)
  rw [div_self ht'.ne',Real.one_rpow,mul_one] at hf
  have hf' := (le_add_of_nonneg_left zero_le_one).trans hf
  have hB := envelope_pos (θ := 1/8) hs hu ht
  have hp (i : ℤ) := stationary_profile h hl hv ht'.le hf' he i
  refine ⟨?_,?_,he⟩
  · intro i
    have hh' : 0 ≤ X.slope 0 (1/8) cap t := by
      have hs' := he
      exact nonneg_of_mul_nonneg_right ((integral_nonneg fun _ => abs_nonneg _).trans hs') hK
    linarith only [hp i,mul_nonneg (abs_nonneg (i:ℝ)) hh',mul_pos hK hB]
  intro p hpt
  have hb (i : ℤ) : (∫ P, |P i| ∂ν) ≤ (2+K)*(D+|(i:ℝ)| * l) := by
    linarith only [hp i,hd,mul_pos hK hD,mul_nonneg (abs_nonneg (i:ℝ)) h₁.le,
      mul_le_mul_of_nonneg_left hlo (mul_nonneg (abs_nonneg (i:ℝ)) hK.le)]
  have hm := tailMomentConstant_pos k (3*K)
  refine (stationary_current h hk hl hv hc htail hpt h₁ hD (by positivity) hb).trans ?_
  unfold currentFactor
  rw [mul_assoc _ K]
  exact mul_le_mul_of_nonneg_left hd' (by positivity)

end Diagram

end TetrominoDeposition.Ages
