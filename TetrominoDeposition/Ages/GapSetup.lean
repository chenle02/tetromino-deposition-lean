/-
Le Chen. Flat scales and the already established inputs to the record argument. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.FlatTerminal
public import TetrominoDeposition.Ages.Cutoff
public import TetrominoDeposition.Ages.Stationary
public import TetrominoDeposition.Ages.AgeTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

/-- Fixed realization, stationary limit and constants already obtained
from the two inputs. The following reductions use only the flat tilt. -/
structure GapSetup (X : Diagram Ω) (ν : Measure (Profile ℝ)) (cap : ℝ) where
  a : ℝ
  γ : ℝ
  c : ℝ
  C : ℝ
  M : ℝ
  k : ℝ
  K : ℝ
  ζ : ℝ
  A : ℝ
  b : ℝ
  L : ℝ
  d : ℝ
  D : ℝ
  ha : 0 < a
  hcap : cap ∈ Ioc (0:ℝ) 1
  hc : 0 < c
  hC : 0 < C
  hM : 0 < M
  hk : 0 < k
  hK : 0 < K
  hζ : 0 < ζ
  hA : 1 < A
  hb : 0 < b
  hL : 0 < L
  hd : 0 < d
  hD : 0 < D
  line : LineInput.{v}
  kernel : X.KernelInput
  scores : X.ScoreBounds a c C
  speed : X.SpeedInput a γ M
  horizons : X.Horizons a (1/8) cap k K
  ratios : X.FlatRatios cap ζ A b L
  stat : X.StationaryBounds cap d D
  limit : X.FlatLimit ν
  inv : X.Invariant ν

namespace GapSetup

variable {ν : Measure (Profile ℝ)} {cap t : ℝ} (G : X.GapSetup ν cap)

include G in
lemma zero_band : |(0:ℝ)| ≤ G.a := by simpa only [abs_zero] using G.ha.le

include G in
lemma B_one (ht : 1 ≤ t) : 1 ≤ X.envelope 0 (1/8) t :=
  (Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1/8)).trans (envelope_lower G.scores G.zero_band ht)

include G in
lemma B_pos (ht : 1 ≤ t) : 0 < X.envelope 0 (1/8) t := zero_lt_one.trans_le (G.B_one ht)

include G in
lemma H_pos (ht : 1 ≤ t) : 0 < X.slope 0 (1/8) cap t :=
  cutoff_pos G.speed G.hcap.1 (zero_lt_one.trans_le ht) (G.B_pos ht) 0

include G in
lemma H_one (ht : 1 ≤ t) : X.slope 0 (1/8) cap t ≤ 1 :=
  (cutoff_greatest G.speed G.hcap.1 (zero_lt_one.trans_le ht) (G.B_pos ht) 0).1.1.2.trans G.hcap.2

include G in
lemma B_le_W (ht : 1 ≤ t) : X.envelope 0 (1/8) t ≤ X.width 0 (1/8) cap t :=
  (le_div_iff₀ (G.H_pos ht)).mpr (mul_le_of_le_one_right (G.B_pos ht).le (G.H_one ht))

include G in
lemma W_one (ht : 1 ≤ t) : 1 ≤ X.width 0 (1/8) cap t := (G.B_one ht).trans (G.B_le_W ht)

include G in
lemma W_pos (ht : 1 ≤ t) : 0 < X.width 0 (1/8) cap t := zero_lt_one.trans_le (G.W_one ht)

include G in
lemma WH (ht : 1 ≤ t) : X.width 0 (1/8) cap t * X.slope 0 (1/8) cap t = X.envelope 0 (1/8) t :=
  div_mul_cancel₀ _ (G.H_pos ht).ne'

end GapSetup

end Diagram

end TetrominoDeposition.Ages
