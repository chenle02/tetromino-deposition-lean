/-
Le Chen. Simultaneous low and high flat heights measured on one marked word. Book L:rc-apart,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Apart.Joint
public import TetrominoDeposition.Ring.Apart.Paths
public import TetrominoDeposition.Ring.Apart.ReturnReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Separation

open Graphical Lift Confined Returns Intervals

/-- This event can be transported by the word law alone. -/
def separated {L : ℕ} (x y : ZMod L) (u a : ℝ) : Set (List (Letter L)) :=
  {w | run w 0 x ≤ u - 3*a ∧ u - a ≤ run w 0 y}

lemma flat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]
    (hm : MarkedClocks α P N M) (ha : 0 < (α:ℝ)) (hL : 6 ≤ L)
    {x y : ZMod L} (far : L ≤ 3 * min (y-x).val (x-y).val)
    {r : Time} {b u a e η : ℝ} (hb : b^2 ≤ (L:ℝ)) (he : e ≤ u - 3*a)
    (hl : localLow P α N M L 0 r x.val {i : ℤ | |(i:ℝ) - (x.val:ℤ)| ≤ (L:ℝ)/8}
      (u - 3*a) η)
    (hr : 9/10 ≤ P.real {ω | u - a ≤ ((sSup (confinedWeights
      (sliceWord L (N ω) (M ω) 0 r) y.val (b^2/16)) : ℤ) : ℝ)})
    (hx : P.real {ω | onRing L r
      (exitStarts (x.val:ℤ) (b^2),(x.val:ℤ),(L:ℝ)/8) e (N ω) (M ω)} ≤ 1/10) :
    8/10 * η ≤ P.real ((fun ω => word L (N ω) (M ω) r) ⁻¹' separated x y u a) := by
  obtain ⟨E,me,ma,hd,read,hp⟩ := hl
  have hi := spatial hm ha hL hb far r (u-a) me
  have both := joint hm ma hd hp hr hi hx
  refine both.trans ?_
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [regular_ae hm.1] with ω hn
  rintro ⟨⟨low,ret⟩,_,no⟩
  have hloc := (read (N ω) (M ω) hn).mp low
  rw [from_zero L hn] at hloc
  have hf := word_fits (L := L) (by omega) (N ω) (M ω) r
  have miss := mt (escape_iff L hn (M ω) r
    (exitStarts (x.val:ℤ) (b^2),(x.val:ℤ),(L:ℝ)/8) e).mpr no
  constructor
  · simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
      flat_upper (b := b) hf (x.val:ℤ) he hloc miss
  · change u - a ≤ ((sSup (confinedWeights
      (sliceWord L (N ω) (M ω) 0 r) y.val (b^2/16)) : ℤ) : ℝ) at ret
    rw [from_zero L hn] at ret
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
      ret.trans (confined_le_run hf (y.val:ℤ) (by positivity))

end TetrominoDeposition.Ring.Separation
