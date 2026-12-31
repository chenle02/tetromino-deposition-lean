/-
Le Chen. Bound an output change by a pinned input at a reachable site. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FailureVariationCover
public import TetrominoDeposition.Ages.OutputCharge
public import TetrominoDeposition.Ages.PinnedInput
public import TetrominoDeposition.Ages.ReadScore
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u T z a H : ℝ}

/-- Use an old winner for a positive change and a straight suffix winner
for a negative change. Neither witness must be chosen measurably. -/
lemma changed_pin {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hT : 0 ≤ T) (hz : 0 ≤ z) (u : ℝ) (y : ℤ) :
    ∃ x : ℤ, (∃ q, X.HasScore z T u x y ω q) ∧
      |X.changedScore u T z y ω| ≤ |X.pinScore u z x ω| := by
  rcases le_total 0 (X.changedScore u T z y ω) with he | he
  · obtain ⟨x,q,hq,hx⟩ := score_cut hn hd (le_refl 0) hz hT u y
    rw [zero_add] at hq
    refine ⟨x,⟨q,hq⟩,?_⟩
    rw [abs_of_nonneg he]
    refine le_trans ?_ (le_abs_self _)
    unfold changedScore pinScore
    linarith only [hx,hq.le_score hn hd]
  obtain ⟨x,hx⟩ := score_winner hn hd z T u y
  have hx' : X.HasScore (0+z) T u x y ω (X.score z T u y ω) := by rwa [zero_add]
  refine ⟨x,⟨_,hx⟩,?_⟩
  rw [abs_of_nonpos he]
  refine le_trans ?_ (neg_le_abs _)
  unfold changedScore pinScore
  linarith only [hx'.prepend hn hd (le_refl 0) hz hT]

lemma failure_pin (h : LineInput.{v}) (hk : X.KernelInput) (hg : X.GradientInput a H)
    (hu : |u| ≤ a) (hT : 0 ≤ T) (hz : 0 ≤ z) {E : Set Ω} (he : X.Reads (X.future z) E)
    (y : ℤ) :
    let b := fun x : ℤ => |(x:ℝ)| * X.law.real (E ∩ {ω | ∃ q, X.HasScore z T u x y ω q})
    Summable b → (∫ ω in E, |X.changedScore u T z y ω| ∂X.law) ≤ H * ∑' x, b x := by
  intro b hb
  let A (x : ℤ) := E ∩ {ω | ∃ q, X.HasScore z T u x y ω q}
  let g (x : ℤ) := (A x).indicator (fun ω => |X.pinScore u z x ω|)
  have ha (x : ℤ) : X.Reads (X.future z) (A x) := by
    refine he.inter ?_
    simpa only [and_true] using (X.future_sees h hk hz le_rfl T).test hk hz hT u x y
      (fun _ => True)
  have hm := (X.clock_cut h z).2.1
  have hi (x : ℤ) : Integrable (g x) X.law :=
    (pin_input h hk hg hu hz x (ha x)).1.abs.indicator₀ ((ha x).nullSet hm)
  have hp (x : ℤ) (ω : Ω) : 0 ≤ g x ω := indicator_nonneg (fun _ _ => abs_nonneg _) _
  rw [← integral_indicator₀ (he.nullSet hm),← tsum_mul_left]
  refine failure_cover ((X.changed_score h u T z y).1.abs.indicator₀ (he.nullSet hm))
    (fun _ => indicator_nonneg (fun _ _ => abs_nonneg _) _) hi hp ?_ (hb.mul_left H) ?_
  · filter_upwards [hk.1] with ω hω
    by_cases hw : ω ∈ E
    · obtain ⟨x,hx,hp'⟩ := changed_pin hω.1 hω.2 hT hz u y
      refine ⟨x,?_⟩
      unfold g
      rwa [indicator_of_mem hw,indicator_of_mem (show ω ∈ A x from ⟨hw,hx⟩)]
    rw [indicator_of_notMem hw]
    exact ⟨0,hp 0 ω⟩
  intro x
  unfold g b
  rw [integral_indicator₀ ((ha x).nullSet hm),← mul_assoc]
  exact (pin_input h hk hg hu hz x (ha x)).2.2

end TetrominoDeposition.Ages.Diagram
