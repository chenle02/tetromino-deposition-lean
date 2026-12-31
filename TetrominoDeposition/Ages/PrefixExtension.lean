/-
Le Chen. One deterministic duration after any prefix stop. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PrefixParameters
public import TetrominoDeposition.Ages.PrefixLink
import Mathlib.Tactic.Ring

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

variable {W b ζ τ Z V J U : ℝ} {x y : ℤ}

def prefixTime (K A : ℝ) := K*(A+K*(K*A))+1
def prefixCost (K L A Z : ℝ) := K*(K*(L*A))+Z*K

lemma prefix_extension (h : LineInput.{v}) (hk : X.KernelInput)
    (hs : X.ScoreBounds a c C) (hv : X.SpeedInput a γ M)
    (ha : 0 < a) (hcap : 0 < cap) (hh : X.Horizons a (1/8) cap k K)
    (hf : X.FlatRatios cap ζ R b L) (hz : 0 < ζ) (hK : 0 < K) (hL : 0 < L)
    (hZ : 1 ≤ Z) (he : 3*K*Real.exp (-k*Z) ≤ 1/4)
    (hA : 1 ≤ A) (hw : 1+4*Z*K ≤ b*A^((1:ℝ)/8)) (ht : 1 ≤ t) :
    ∃ T Q : ℝ, t ≤ T ∧ T ≤ prefixTime K A*t ∧
      Q ≤ prefixCost K L A Z*X.envelope 0 (1/8) t ∧
      ∀ s ∈ Icc 0 t, ∀ x y : ℤ, |(x:ℝ)-y| ≤ X.width 0 (1/8) cap t →
        1/2 ≤ X.law.real (X.success s (T-s) 0 Q x y) := by
  have hu : |(0:ℝ)| ≤ a := by simpa using ha.le
  have ht' := zero_lt_one.trans_le ht
  have hat := le_mul_of_one_le_left ht'.le hA
  have h₁ := ht.trans hat
  have hB := envelope_pos (θ := 1/8) hs hu ht
  have hH : 0 < X.slope 0 (1/8) cap t := cutoff_pos hv hcap ht' hB 0
  obtain ⟨l,D,_,hD,hl,_,hd,_,htail,_⟩ := flat_terminal hs ha hh ht
  obtain ⟨g,E,_,_,_,_,hE,hV,_,τ,hτ,j,hj,hsteer⟩ := flat_terminal hs ha hh h₁
  have hratio := (hf t ht (A*t) hat).2.2.1
  have hm := flat_ratio_upper hf hz hL hB ht hat
  rw [mul_div_cancel_right₀ _ ht'.ne'] at hm hratio
  have hw' := (prefix_width hB hH hl hd hK hZ hw hratio).trans hV
  refine ⟨τ+t,K*E+Z*D,le_add_of_nonneg_left hτ.1,?_,?_,?_⟩
  · have hv' := ((hh 0 hu).1 (A*t) h₁).2.1
    have hr : Real.sqrt (A*t) ≤ A*t := Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h₁,
      by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans h₁) h₁⟩
    have h₀ := hE.trans (mul_le_mul_of_nonneg_left
      (hv'.trans (mul_le_mul_of_nonneg_left hr hK.le)) hK.le)
    refine (add_le_add (hτ.2.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl h₀) hK.le)) le_rfl).trans_eq ?_
    unfold prefixTime
    ring
  · have h₀ := hE.trans (mul_le_mul_of_nonneg_left hm hK.le)
    refine (add_le_add (mul_le_mul_of_nonneg_left h₀ hK.le)
      (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hZ))).trans_eq ?_
    unfold prefixCost
    ring
  intro s hs' x y hx
  refine prefix_link h hk htail (hH.trans_le hl) hD hZ he hτ.1 hw' ?_ hs' hx
  intro i hi
  exact hsteer i (by rw [hj rfl,Int.cast_zero,sub_zero]; exact hi)

end Diagram

end TetrominoDeposition.Ages
