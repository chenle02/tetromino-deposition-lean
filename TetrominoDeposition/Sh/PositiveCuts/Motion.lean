/- Le Chen. R1. Positive cuts. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.PositiveCuts.Bulk

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {S : Scales} {L r Z w h : ℝ} {s : Vacancy.Trial}

/-- Transfer displacements from the two ordinary paths to distances
from the requested cut. Include the intermediate site at zero. -/
lemma window_of_motion (hz : 0 ≤ Z) (hw : 0 ≤ S.W r) (hl : 5*L ≤ S.B r)
    (hm : ∀ opt ∈ sixOptions, ∀ J p i q v, s.Runs opt J p i q v →
      s.best J - S.B r ≤ v → AtCut s.o p i q (S.W r) →
      ∀ a, IsLayer none a → |time a| ≤ 8*r →
        let x := if time a ≤ 0 then p.site (s.place a) else q.site (s.place a)
        let y := if time a ≤ 0 then p.finish else q.start
        |(x : ℝ) - y| ≤ Z*S.W r ∧ (|time a| ≤ h*r → |(x : ℝ) - y| ≤ w/2*S.W r)) :
    Window S L r (Z+1) w h s := by
  intro opt ho J p i q v hrun hslack hcut
  obtain ⟨hp,hi,hq⟩ := hcut
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (w/2)) hw
  rw [one_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (w/2)) hw
  have h₃ : S.W r ≤ (Z+1)*S.W r := by nlinarith
  refine ⟨⟨hp.trans (h₁.trans h₃),hi.trans (h₁.trans h₃),hq.trans (h₁.trans h₃)⟩,?_⟩
  intro a ha ha'
  obtain ⟨hb,hb'⟩ := hm opt ho J p i q v hrun (by linarith)
    ⟨hp.trans h₁,hi.trans h₁,hq.trans h₁⟩ a ha ha'
  let y := if time a ≤ 0 then p.finish else q.start
  have hy : |(y:ℝ)-s.o.2| ≤ min 1 (w/2)*S.W r := by unfold y; split <;> assumption
  refine ⟨(abs_sub_le _ (y:ℝ) _).trans ((add_le_add hb (hy.trans h₁)).trans_eq ?_),
    fun he => (abs_sub_le _ (y:ℝ) _).trans ((add_le_add (hb' he.le) (hy.trans h₂)).trans_eq ?_)⟩
  · ring
  · ring

lemma most_both {ρ n e : ℝ} {F G H : ℕ → Prop}
    (hf : Most ρ n (e/2) F) (hg : Most ρ n (e/2) G)
    (h : ∀ j ∈ scales ρ n, F j → G j → H j) : Most ρ n e H := by
  let I := scales ρ n
  have hs : (I.filter fun j => ¬ H j) ⊆
      (I.filter fun j => ¬ F j) ∪ (I.filter fun j => ¬ G j) := by
    intro j hj
    obtain ⟨hj',hh⟩ := Finset.mem_filter.mp hj
    by_cases ho : F j
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hj',fun hm => hh (h j hj' ho hm)⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hj',ho⟩))
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add] at hc'
  exact ⟨hf.1,hc'.trans ((add_le_add hf.2 hg.2).trans_eq (by ring))⟩

end TetrominoDeposition.Sh.Refill
