/-
Le Chen. The first width pays for rounding anywhere in the chosen block. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapPick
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

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

lemma gap_pick_profile (G : X.GapSetup ν cap) (ht : X.HitList cap T) (hl : X.LongLists cap T)
    (J : ℕ) (hd : 0 < δ) (P : ℕ) :
    ∃ (j n : ℕ) (b : ℝ), P ≤ j ∧ 0 < b ∧ b ≤ X.slope 0 (1/8) cap (T j) ∧
      X.slope 0 (1/8) cap (T j) ≤ 2*b ∧ (2:ℝ)^n ≤ X.width 0 (1/8) cap (T j) ∧
      X.width 0 (1/8) cap (T j) < 2*(2:ℝ)^n ∧ J ≤ n ∧
      (∀ i : ℤ, (∫ P, |P i| ∂ν) ≤ (1+2*G.D)*b*(δ*X.width 0 (1/8) cap (T j)+|(i:ℝ)|)) ∧
      gapEnergy ν b (n-J) ≤ 4*(1+2*G.D)+2 ∧ gapEnergy ν b (n-J)-gapEnergy ν b (n+1) ≤ δ := by
  obtain ⟨i,j,n,b,hj,hb,hl,hu,he,h₀,hw,hw',hn,hg,hg'⟩ := gap_pick G ht hl J hd P
  have hD := G.hD
  refine ⟨j,n,b,hj,hb,hl,hu,hw,hw',hn,?_,by linarith only [hg,hD],hg'⟩
  intro x
  have hh := ((G.stat.2 ν G.limit).2 (T i) (ht.one i)).1 x
  rw [he] at hh
  rw [← G.WH (ht.one j)] at h₀
  have hw₀ := G.W_pos (ht.one j)
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu hw₀.le) hd.le)
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ hD.le,
    mul_nonneg hb.le (abs_nonneg (x:ℝ)),mul_pos hb (mul_pos hd hw₀)]

end Diagram

end TetrominoDeposition.Ages
