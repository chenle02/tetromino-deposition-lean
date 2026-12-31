/-
Le Chen. A countable set of deterministic probes for the two faces and the interior. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.LocalWide
public import TetrominoDeposition.Shells.Selected.TraceStrip

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

abbrev Stamp := Bool ⊕ ℚ

def stamp (a b : ℝ) : Stamp → Layer
  | .inl false => before a
  | .inl true => after b
  | .inr q => before q

def ProbeIn (a b : ℝ) (c : Layer) := IsLayer none c ∧ c ∈ Icc (before a) (after b)

variable {a b t : ℝ} {s : Set ℝ}

lemma stamp_rat (q : ℚ) (ha : a < q) (hb : (q:ℝ) < b) :
    ProbeIn a b (stamp a b (.inr q)) :=
  ⟨.inl rfl,Selected.before_mono ha.le,Prod.Lex.le_iff.mpr (.inl hb)⟩

lemma stamp_left (hs : s.Finite) (ha : a < t) (hb : t ≤ b) :
    ∃ r : Stamp, ProbeIn a b (stamp a b r) ∧
      ∀ u ∈ s, after u ≤ stamp a b r ↔ after u ≤ before t := by
  have hf := (hs.inter_of_left (Iio t)).insert a
  obtain ⟨x,hx,hm⟩ := hf.toFinset.exists_max_image id
    ⟨a,hf.mem_toFinset.mpr (mem_insert _ _)⟩
  have hax : a ≤ x := hm a (hf.mem_toFinset.mpr (mem_insert _ _))
  have hxt : x < t := by
    rcases hf.mem_toFinset.mp hx with h|h
    · exact h.symm ▸ ha
    · exact h.2
  obtain ⟨q,hq,hqt⟩ := exists_rat_btwn hxt
  refine ⟨.inr q,stamp_rat q (hax.trans_lt hq) (hqt.trans_le hb),fun u hu => ?_⟩
  refine ⟨fun h => h.trans (Selected.before_mono hqt.le),fun h => ?_⟩
  have hut : u < t := by
    rcases Prod.Lex.le_iff.mp h with h|h
    · exact h
    · exact absurd h.2 (by decide : ¬ (2 : Fin 3) ≤ 0)
  have hux : u ≤ x := hm u (hf.mem_toFinset.mpr (.inr ⟨hu,hut⟩))
  exact Prod.Lex.le_iff.mpr (.inl (hux.trans_lt hq))

lemma stamp_right (hs : s.Finite) (ha : a ≤ t) (hb : t < b) :
    ∃ r : Stamp, ProbeIn a b (stamp a b r) ∧
      ∀ u ∈ s, after u ≤ stamp a b r ↔ after u ≤ after t := by
  have hf := (hs.inter_of_left (Ioi t)).insert b
  obtain ⟨x,hx,hm⟩ := hf.toFinset.exists_min_image id
    ⟨b,hf.mem_toFinset.mpr (mem_insert _ _)⟩
  have hxb : x ≤ b := hm b (hf.mem_toFinset.mpr (mem_insert _ _))
  have htx : t < x := by
    rcases hf.mem_toFinset.mp hx with h|h
    · exact h.symm ▸ hb
    · exact h.2
  obtain ⟨q,hq,hqx⟩ := exists_rat_btwn htx
  refine ⟨.inr q,stamp_rat q (ha.trans_lt hq) (hqx.trans_le hxb),fun u hu => ?_⟩
  refine ⟨fun h => Selected.after_mono (le_of_not_gt fun hut => ?_),
    fun h => h.trans (Prod.Lex.le_iff.mpr (.inl hq))⟩
  have hxu : x ≤ u := hm u (hf.mem_toFinset.mpr (.inr ⟨hu,hut⟩))
  exact (hqx.trans_le hxu).not_ge (time_mono h)

end TetrominoDeposition.Shells.Interior
