/-
Le Chen. A distant tied maximizer forces a failure in the prefix or the suffix. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.Stationary
public import TetrominoDeposition.Ages.PrefixBound
public import TetrominoDeposition.Ages.PrefixCover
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

variable {W b ζ τ Z V J U : ℝ} {x y : ℤ}

lemma prefix_leaves (ht : X.Tails k K 0 t l D 0) (ht' : 0 ≤ t)
    (hH : 0 < H) (hB : 0 < B) (hl : H ≤ l) (hd : D ≤ K*B) (hD : 0 < D)
    (hz : 1 ≤ z) (hV : 4*(U+2*K) ≤ V)
    (hpre : X.law.real {ω | ∃ s ∈ Icc 0 t, ∃ i : ℤ,
      U*z*B + H*|(i:ℝ)|/8 < X.score 0 s 0 i ω-s*X.speed 0} ≤ U*Real.exp (-b*z)) :
    X.law.real (X.leaves t (V*z*(B/H))) ≤
      U*Real.exp (-b*z)+2*K*Real.exp (-k*z) := by
  obtain ⟨hh,hf⟩ := ht t le_rfl z hz
  have ht₁ := hh 0 0 le_rfl (by rw [sub_self]; exact (div_pos hD (hH.trans_le hl)).le)
  have ht₂ := hf t ⟨ht',le_rfl⟩
  rw [sub_self] at ht₂
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hpre
    ((measureReal_union_le _ _).trans ((add_le_add ht₁ ht₂).trans_eq (by ring)))))
  refine measureReal_mono ?_
  rintro ω ⟨s,hs,i,q,hi,hq,he⟩
  by_contra hno
  obtain ⟨hp,hno'⟩ := not_or.mp hno
  obtain ⟨hup,hdn⟩ := not_or.mp hno'
  have h₁ : X.score 0 s 0 i ω-s*X.speed 0 ≤ U*z*B+H*|(i:ℝ)|/8 :=
    le_of_not_gt fun h' => hp ⟨s,hs,i,h'⟩
  have h₂ : q-(t-s)*X.speed 0+(l/2)*|(i:ℝ)| ≤ z*D := by
    refine le_of_not_gt fun h' => hup ⟨t-s,⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩,
      0,⟨le_rfl,le_rfl⟩,i,q,?_,?_⟩
    · rwa [sub_sub_cancel]
    simpa only [Int.cast_zero,sub_zero,zero_mul] using h'
  have h₃ : t*X.speed 0-X.score 0 t 0 0 ω ≤ z*D := not_lt.mp hdn
  rw [← mul_div_assoc,div_lt_iff₀ hH] at hi
  have hz' := zero_lt_one.trans_le hz
  linarith only [he,h₁,h₂,h₃,hi,mul_le_mul_of_nonneg_left hd hz'.le,
    mul_le_mul_of_nonneg_right hl (abs_nonneg (i:ℝ)),
    mul_le_mul_of_nonneg_right hV (mul_pos hz' hB).le,
    mul_nonneg hH.le (abs_nonneg (i:ℝ))]

end Diagram

end TetrominoDeposition.Ages
