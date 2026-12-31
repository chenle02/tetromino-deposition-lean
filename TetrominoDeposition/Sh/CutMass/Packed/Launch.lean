/- Le Chen. A4. Translate departure additions to launches in backward age. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Keep
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

variable {n m : Counts} {d : Data} {z : Point} {b W : ℝ}

lemma launched (hn : regular n) {s : ℝ} {k : Cell.Tag}
    (h : Launch (axis n) s k) :
    ∃ t : Time, s = -(t : ℝ) ∧ ring n k.1 t ∧ true = k.2 := by
  rcases k with ⟨i,e⟩
  by_cases hs : 0 < s
  · simp only [Launch, axis, ite_eq_left hs, Cell.storeField, Cell.fieldOf, Int.toNat_natCast] at h
    have hh := ((Cell.stream_ring zero_regular full e).mp h).1.2
    exact (Nat.not_lt_zero _ hh).elim
  · let t := (-s).toNNReal
    have he : s = -(t : ℝ) := by simp [t,Real.coe_toNNReal _ (neg_nonneg.mpr (not_lt.mp hs))]
    rw [he] at h
    exact ⟨t,he,(launch_pre hn t i e).mp h⟩

lemma inclusion (hn : regular n) (hm : regular m) (keep : ∀ i t, ring n i t → ring m i t)
    (s : ℝ) (k : Cell.Tag) (h : Launch (axis n) s k) : Launch (axis m) s k := by
  obtain ⟨t,rfl,hr,he⟩ := launched hn h
  exact (launch_pre hm _ _ _).mpr ⟨keep _ _ hr,he⟩

lemma added (hn : regular n) (hm : regular m) (had : Addition.Adds d.T z b W n m)
    (s : ℝ) (k : Cell.Tag) (h : Launch (axis m) s k) (h' : ¬ Launch (axis n) s k) :
    s ∈ Icc (z.1-d.T) (z.1-d.T+b) ∧ |(k.1 : ℝ)-z.2| ≤ W := by
  obtain ⟨t,rfl,hr,he⟩ := launched hm h
  obtain ⟨⟨hl,hu⟩,hw⟩ := had.2 k.1 t hr fun h₀ =>
    h' ((launch_pre hn _ _ _).mpr ⟨h₀,he⟩)
  exact ⟨⟨by linarith,by linarith⟩,hw⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
