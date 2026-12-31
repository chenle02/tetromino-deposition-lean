/-
Le Chen. S6 insertion. An increment of the two left limits detects the reflected half-open
interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ReadRecord
public import TetrominoDeposition.Shells.Selected.PatchRegular
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

open Graphical (Counts regular ring arrival arrival_spec arrival_horizon)

private lemma read_left_jump {n : Counts} (hn : regular n) (i : ℤ) {a b : Time} (hab : a ≤ b) :
    leftLim (n i) a < leftLim (n i) b ↔ ∃ t ∈ Ico a b, ring n i t := by
  have hm := (hn i).2.1
  constructor
  · intro h
    have hp : 0 < b := by
      rcases lt_or_eq_of_le hab with h'|rfl
      · exact (show (0:Time) ≤ a from bot_le).trans_lt h'
      · exact ((lt_irrefl _) h).elim
    have := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
    obtain ⟨u,hu,he⟩ := ((show ∀ᶠ u in 𝓝[<] b, u < b from self_mem_nhdsWithin).and
      (Selected.patch_left_const hn i b)).exists
    have hl : leftLim (n i) a < n i u := h.trans_eq he.symm
    obtain ⟨hr,hk⟩ := arrival_spec hn hl
    refine ⟨_,⟨?_,(arrival_horizon _ _ _ _).trans_lt hu⟩,hr⟩
    exact le_of_not_gt fun ht => hr.2.not_ge ((hm.le_leftLim ht).trans hk.ge)
  · rintro ⟨t,⟨ha,hb⟩,hr⟩
    exact ((hm.leftLim ha).trans_lt hr.2).trans_le (hm.le_leftLim hb)

lemma reverseOpen_jump {X : AxisZ} (hx : RegularAxis X) (z : Tag) {l r : ℝ} (hlr : l ≤ r) :
    reverseOpen X z r < reverseOpen X z l ↔
      ∃ t : ℝ, t < 0 ∧ t ∈ Ioc l r ∧ Launch X t z := by
  let n := Diameter.streams false z.2 X
  have hn : Graphical.regular n := Diameter.streams_regular hx false z.2
  have h (t : ℝ) (ht : t < 0) : Launch X t z ↔ ring n z.1 (-t).toNNReal := by
    rw [Launch,ite_eq_right ht.not_gt,abs_of_neg ht]
    rfl
  change leftLim (n z.1) (-r).toNNReal < leftLim (n z.1) (-l).toNNReal ↔ _
  rw [read_left_jump hn _ (Real.toNNReal_mono (neg_le_neg hlr))]
  constructor
  · rintro ⟨s,⟨hs,ht⟩,hj⟩
    have hp : 0 < (s:ℝ) := hj.1
    have h₁ := Real.toNNReal_le_iff_le_coe.mp hs
    have h₂ : (s:ℝ) < -l := lt_of_not_ge fun he =>
      ht.not_ge (Real.toNNReal_le_iff_le_coe.mpr he)
    have h₃ : -(s:ℝ) < 0 := neg_neg_of_pos hp
    refine ⟨-(s:ℝ),h₃,⟨by linarith,by linarith⟩,(h _ h₃).mpr ?_⟩
    rwa [neg_neg,Real.toNNReal_coe]
  · rintro ⟨t,ht,⟨h₁,h₂⟩,hj⟩
    refine ⟨(-t).toNNReal,⟨Real.toNNReal_mono (neg_le_neg h₂),?_⟩,(h _ ht).mp hj⟩
    exact (Real.toNNReal_lt_toNNReal_iff (neg_pos.mpr (h₁.trans ht))).mpr (neg_lt_neg h₁)

end TetrominoDeposition.Shells.Insertion
