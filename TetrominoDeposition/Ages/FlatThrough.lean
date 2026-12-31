/-
Le Chen. Using the least admissible allowance for all remainders. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ThroughMoment
public import TetrominoDeposition.Ages.EnvelopeBudget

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

lemma flat_through (h : LineInput.{v}) (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (ha : 0 < a) (hc : 0 < k) (hh : X.Horizons a (1/8) cap k K) :
    X.FlatThrough (tailMomentConstant k (2*K)*K) := by
  intro t ht p hp
  have hu : |(0:ℝ)| ≤ a := by simpa using ha.le
  obtain ⟨_,_,ho,hm,_⟩ := (hh 0 hu).1 t ht
  obtain ⟨n,hn,_,hb,_⟩ := hm
  have had : X.Admissible 0 (1/8) cap t (2^n) := hn.1
  have hr : t ∈ Icc 1 t := right_mem_Icc.mpr ht
  have ht' := ho _ had.1 _ hr
  obtain ⟨ξ,_,hx⟩ := (ht'.2.2.2.2.2 had).1
  have hd := budget_pos (θ := 1/8) hs hu had.1 hr
  obtain ⟨hi,hf,hv⟩ := through_moment h hk hc hx hp ht'.1 hd
  have hn' := tailMomentConstant_pos k (2*K)
  have hle := mul_le_mul_of_nonneg_left hb.2 hn'.le
  rw [mul_assoc]
  exact ⟨hi,hf.trans hle,hv.trans (pow_le_pow_left₀ (mul_pos hn' hd).le hle _)⟩

lemma FlatThrough.second (hf : X.FlatThrough K) (t : ℝ) (ht : 0 ≤ t) :
    MemLp (X.score 0 t 0 0) 2 X.law :=
  (hf (max 1 t) (le_max_left _ _) t ⟨ht,le_max_right _ _⟩).1

end Diagram

end TetrominoDeposition.Ages
