/-
Le Chen. Unit A3 AffineCombination: package one good piece of a `k`-way
strip split into `SlabStripProp` on that piece's physical slab with its
deterministic floor centre `⌊p0 + ν*(k*T - j*T - T)⌋`.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.ReverseBridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

def pieceCentre (p0 : ℤ) (ν : ℝ) (k T : ℝ) (j : ℕ) : ℤ :=
  ⌊(p0 : ℝ) + ν * (((k : ℝ) * T) - (j : ℝ) * T - T)⌋

lemma piece_slab_data {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
    {v ν T R_in loss_in : ℝ} {p0 : ℤ} {k : ℕ}
    (hn : good (X.N ω)) (hk : 1 ≤ k) (hT : 0 < T)
    (hp : inStrip X v ν ((k : ℝ) * T) R_in loss_in p0 true ω) :
    ∃ j : Fin k, SlabStripProp X (X.N ω) (marks (X.B ω))
      (X.physical ((j.val : ℝ) * T)) v ν T (R_in + 1) (loss_in / (k : ℝ))
      (pieceCentre p0 ν (k : ℝ) T j.val) := by
  obtain ⟨j, xin, xout, kmax, p_piece, lm, w_piece, hj, hrp, hpass, hrewk,
    hposp, hppeq, hwle⟩ := exists_good_piece hn hk hT hp
  refine ⟨⟨j, hj⟩, ?_⟩
  have hjp : pieceCentre p0 ν (k : ℝ) T j = p_piece := hppeq.symm
  have ha0 : (0 : ℝ) ≤ (j : ℝ) * T := mul_nonneg (Nat.cast_nonneg j) hT.le
  have hright : X.physical ((j : ℝ) * T) + X.physical T =
      X.physical (((j + 1 : ℕ) : ℝ) * T) := by
    rw [← X.physical_add ha0 hT.le]
    congr 1
    push_cast
    ring
  have hcut (s : ℝ) (hs0 : 0 ≤ s) : X.physical ((j : ℝ) * T) + X.physical s =
      X.physical ((j : ℝ) * T + s) := (X.physical_add ha0 hs0).symm
  unfold SlabStripProp
  have hrw' : Route (X.N ω) (marks (X.B ω)) (X.physical ((j : ℝ) * T)) xout
      (Ioc (X.physical ((j : ℝ) * T))
        (X.physical ((j : ℝ) * T) + X.physical T)) lm xin w_piece := by
    rw [hright]
    exact hrp
  refine ⟨lm, xin, xout, w_piece, hrw', ?_, ?_⟩
  · simpa only [neg_div] using hrewk
  · intro s hs z later earlier a b' hlater hearlier hcat hq
    have hl_p := hlater
    have he_p := hearlier
    rw [hcut s hs.1, hright] at hl_p
    rw [hcut s hs.1] at he_p
    have hb := hposp s hs.1 hs.2 z later earlier a b' hl_p he_p hcat hq
    have hb2 : |(z : ℝ) - (pieceCentre p0 ν (k : ℝ) T j : ℝ) - ν * (T - s)| ≤ R_in + 1 := by
      rw [hjp]
      exact hb
    exact hb2

end A3
end Rays
end TetrominoDeposition.Speed
