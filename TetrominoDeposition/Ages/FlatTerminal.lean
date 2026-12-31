/-
Le Chen. The flat tail and steering laws at terminal duration. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FlatThrough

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

lemma flat_terminal (hs : X.ScoreBounds a c C) (ha : 0 < a)
    (hh : X.Horizons a (1/8) cap k K) (ht : 1 ≤ t) :
    ∃ l D : ℝ, 0 < l ∧ 0 < D ∧ X.slope 0 (1/8) cap t ≤ l ∧
      X.envelope 0 (1/8) t ≤ D ∧ D ≤ K*X.envelope 0 (1/8) t ∧
      X.width 0 (1/8) cap t ≤ D/l ∧ X.Tails k K 0 t l D 0 ∧
      X.Steering K 0 t D (D/l) := by
  have hu : |(0:ℝ)| ≤ a := by simpa using ha.le
  obtain ⟨_,_,ho,hm,_⟩ := (hh 0 hu).1 t ht
  obtain ⟨n,hn,_,hD,hl,hw⟩ := hm
  have had : X.Admissible 0 (1/8) cap t (2^n) := hn.1
  have hr : t ∈ Icc 1 t := right_mem_Icc.mpr ht
  have hh' := ho _ had.1 _ hr
  obtain ⟨⟨ξ,hξ,htail⟩,_,hst⟩ := hh'.2.2.2.2.2 had
  rw [hξ rfl] at htail
  exact ⟨_,_,hh'.1,budget_pos (θ := 1/8) hs hu had.1 hr,hl.1,hD.1,hD.2,hw.1,htail,hst⟩

end Diagram

end TetrominoDeposition.Ages
