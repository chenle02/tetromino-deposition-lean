/- Le Chen. Square A4, the left limit gives a reader of the closed exterior. -/
module

public import TetrominoDeposition.Sh.AnchorTestCount.PartsTarget
public import TetrominoDeposition.Sh.CutMass.Packed.Local
public import TetrominoDeposition.Cell.SlabRedrawReal
public import TetrominoDeposition.Mix.PathSumCount
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorTestCount

open Graphical
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : Counts} {J : Set ℤ} {a b : Time} {Q : Refill.Box}

open Cuts.Parts.Supply.Packed (increment_le)

def Window (Q : Refill.Box) (J : Set ℤ) (a b : Time) : Prop :=
  ∀ i t, 0 < t → (region Q i t ↔ i ∈ J ∧ a ≤ t ∧ t ≤ b)

lemma window_exists (Q : Refill.Box) : ∃ J a b, a ≤ b ∧ Window Q J a b := by
  let l := (Q.d.T:ℝ) - Q.b.1 - 6*Q.r
  let h := (Q.d.T:ℝ) - Q.b.1 + 6*Q.r
  by_cases hl : l ≤ h
  · refine ⟨{i | |(i:ℝ) - Q.b.2| ≤ Q.D*Q.W + 0}, l.toNNReal, h.toNNReal,
      Real.toNNReal_mono hl, ?_⟩
    intro i t ht
    have ht' : 0 < (t:ℝ) := ht
    have hu : t ≤ h.toNNReal ↔ (t:ℝ) ≤ h := by
      change (t:ℝ) ≤ (h.toNNReal:ℝ) ↔ _
      rw [Real.coe_toNNReal', le_max_iff, or_iff_left ht'.not_ge]
    simp only [region, Refill.Box.inside, mem_ofPred, abs_le, hu, Real.toNNReal_le_iff_le_coe]
    dsimp [l,h]
    exact ⟨fun ⟨⟨h₁,h₂⟩,he⟩ => ⟨he,by linarith,by linarith⟩,
      fun ⟨he,h₁,h₂⟩ => ⟨⟨by linarith,by linarith⟩,he⟩⟩
  refine ⟨∅,0,0,le_rfl,?_⟩
  intro i t _
  suffices ¬region Q i t by simp [this]
  intro hc
  have := abs_nonneg ((Q.d.T:ℝ)-t-Q.b.1)
  exact hl (by dsimp [l,h]; linarith [hc.1])

lemma count_congr {i : ℤ} {t : Time} (hm : regular m) (hn : regular n)
    (he : ∀ u ∈ Ioc 0 t, ring m i u ↔ ring n i u) : m i t = n i t := by
  have h := le_antisymm (increment_le hm hn fun u hu => (he u hu).mp)
    (increment_le hn hm fun u hu => (he u hu).mpr)
  simpa [(hm i).1, (hn i).1] using h

lemma filled_unique {x y : Counts} (hx : Q.Filled m n x) (hy : Q.Filled m n y) : x = y := by
  funext i t
  exact count_congr hx.1.1 hy.1.1 fun u _ => (hx.2 i u).trans (hy.2 i u).symm

def past (a : Time) (m : Counts) (i : ℤ) :=
  ⨆ k : ℕ, if denseSeq Time k < a then m i (denseSeq Time k) else 0

lemma past_eq (hm : regular m) (i : ℤ) (hq : ¬ring m i a) : past a m i = m i a := by
  let f := fun k => if denseSeq Time k < a then m i (denseSeq Time k) else 0
  have hf (k) : f k ≤ m i a := by
    dsimp [f]
    split
    · exact (hm i).2.1 (by order)
    · exact Nat.zero_le _
  refine le_antisymm (ciSup_le hf) ?_
  rcases eq_or_ne a 0 with h|h
  · rw [h,(hm i).1]; exact Nat.zero_le _
  have ha : 0 < a := pos_iff_ne_zero.mpr h
  obtain ⟨q,hq',hq''⟩ := Cell.left_near (hm i).2.1 ha
  obtain ⟨_,⟨k,rfl⟩,h₁,h₂⟩ := (denseRange_denseSeq Time).exists_between hq'
  refine le_trans ?_ (le_ciSup (f := f) ⟨m i a,forall_mem_range.mpr hf⟩ k)
  simp only [f, ite_eq_left h₂, hq'' _ h₁.le h₂]
  exact not_lt.mp fun hlt => hq ⟨ha,hlt⟩

def patch (J : Set ℤ) (a b : Time) (m n : Counts) : Counts := fun i t =>
  if i ∈ J then (if t < a then m i t else past a m i) +
    (n i (max a (min t b)) - n i a) + (m i (max t b) - m i b)
  else m i t

lemma patch_meas (J : Set ℤ) (a b : Time) :
    Measurable (fun p : Counts × Counts => patch J a b p.1 p.2) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun t => ?_
  have hp : Measurable fun p : Counts × Counts => past a p.1 i := by
    apply Measurable.iSup
    intro k
    split <;> fun_prop
  unfold patch
  split
  · split <;> fun_prop
  · fun_prop

lemma patch_off {x : Counts} (hw : Window Q J a b) (hm : regular m) (hn : regular n)
    (he : ∀ i t, ¬region Q i t → (ring m i t ↔ ring n i t)) :
    patch J a b m x = patch J a b n x := by
  funext i t
  by_cases hi : i ∈ J
  · have hf (u : Time) (hu : u < a) : m i u = n i u := by
      refine count_congr hm hn fun v hv => he i v fun h => ?_
      exact (hv.2.trans_lt hu).not_ge ((hw i v hv.1).mp h).2.1
    have hp : past a m i = past a n i := by
      unfold past
      congr 1
      funext k
      split
      · exact hf _ (by assumption)
      · rfl
    have hr (u) (hu : u ∈ Ioc b (max t b)) := he i u fun h =>
      hu.1.not_ge ((hw i u (bot_le.trans_lt hu.1)).mp h).2.2
    have hr' := le_antisymm (increment_le hm hn fun u hu => (hr u hu).mp)
      (increment_le hn hm fun u hu => (hr u hu).mpr)
    simp only [patch, ite_eq_left hi, hp, hr']
    split
    · rw [hf _ (by assumption)]
    · rfl
  simp only [patch, ite_eq_right hi]
  exact count_congr hm hn fun u hu => he i u fun h => hi ((hw i u hu.1).mp h).1

end TetrominoDeposition.Sh.AnchorTestCount
