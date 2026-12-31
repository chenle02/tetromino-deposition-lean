/-
Le Chen. P:sh-chord B5. Splitting a maximizing path and bounding the two exposed heights.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Remote
public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Halves
public import TetrominoDeposition.Cell.LegCut

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

open TwoOutputs

omit [MeasurableSpace Ω] in
lemma split (hμ : 0 < chordClock μ) {ω : Ω} (hn : good (N ω)) (hd : exactDepth (N ω))
    (hr : 0 ≤ r) (h : ω ∉ remote μ N B (r+r)) (v : ℝ)
    {y : ℤ} (hy : y ∈ Boxes.sites (r+r)) :
    chordScore μ N B (r+r) 0 y ω - (r+r)*v ≤ topSum μ v r (recordOf N B ω) := by
  let t := chordTime μ r
  have ht : chordTime μ (r+r) = t+t := age_time hμ hr hr
  have hw := winning_leg hn hd (B ω) (initialWindow (t+t)) y .output 0
  obtain ⟨z,g,l,he,hl,hp⟩ := leg.cut (s := t) (t := t) hw hn
  have hz : passage (N ω) (B ω) t (t+t) z y ≠ ⊥ := by
    obtain ⟨q,hq,_⟩ := hl
    exact ne_bot_of_gt ((WithBot.bot_lt_coe q).trans_le hq)
  have hz' := inside hn (add_nonneg hr hr) hy h (t := t) (by rw [ht]; exact le_self_add)
    (by rw [ht]; exact hz : passage (N ω) (B ω) t (chordTime μ (r+r)) z y ≠ ⊥)
  have hi : z ∈ Boxes.sites (6*r) := site_of_abs (by linarith)
  have hj : y ∈ Boxes.sites (2*r) := by rwa [two_mul]
  have he₁ : g ≤ Trial.flat t z (atCut t (N ω,B ω)) := by
    rw [Trial.flat_past hn hd]
    exact he.to_output (v := initialWindow t) hn hd
  have hl₁ : l ≤ Trial.flat t y (resumeAt t (N ω,B ω)) := by
    rw [Trial.flat,future_read hn hd,laterScores,move_initial]
    exact hl.to_output (v := spanWindow t t) hn hd
  have he₂ := (sub_le_sub he₁ (le_refl (r*v))).trans
    (cap_le (L := r*v) hi (atCut t (N ω,B ω)))
  have hl₂ := (sub_le_sub hl₁ (le_refl (r*v))).trans
    (cap_le (L := r*v) hj (resumeAt t (N ω,B ω)))
  rw [chordScore,scoreFromZero,ht]
  change lineScore (N ω) (B ω) y (initialWindow (t+t)) .output 0 ≤ g + l at hp
  change _ ≤ cap t (r*v) ⌊6*r⌋₊ 0 (atCut t (N ω,B ω)) +
    cap t (r*v) ⌊2*r⌋₊ 0 (resumeAt t (N ω,B ω))
  linarith only [hp,he₂,hl₂]

/-- D. The older interval needs radius 6r and the later one 2r, where r is half the total
normalized time. -/
theorem top_le (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) (hr : 0 ≤ r) (v : ℝ) :
    ∀ᵐ ω ∂P, ω ∉ remote μ N B (r+r) →
      X μ N B v (r+r) ω ≤ topSum μ v r (recordOf N B ω) := by
  filter_upwards [search_event hc.1] with ω hw hω
  have : Nonempty (Boxes.sites (r+r)) := ⟨⟨0,Boxes.zero_site _⟩⟩
  exact ciSup_le fun i => max_le (split hμ hw.1 hw.2 hr hω v i.property) (top_pos _ _ _ _)

end TetrominoDeposition.Sh.ChordEdge.FullMoment
