/-
Le Chen. Runs of small slack that visit near the cut are controlled, by the long paths of
test 1. This is the range that test 3 asks for. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchEnds
public import TetrominoDeposition.Exchange.OptionsStays

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables Exchange.System

variable {s : System} {i J : Bool} {o : ZeroOption} {p q : History} {c g v : ℝ}

/-- A class with an ordinary run has a finite best value. -/
lemma best_real (hA : s.Admissible) (h : s.Runs none J p c) :
    PriceSample.mABot s.counts s.bits s.hor.toNNReal (s.offers J) ≠ ⊥ := by
  obtain ⟨hv,j,hj,_⟩ := runs_offer.mp h
  have h1 := toPast_across hA hv le_rfl le_rfl
  have e3 : moveLayer (-s.rest) (before (-s.cut.1)) = before (-(s.hor.toNNReal:ℝ)) := by
    rw [moveLayer_before,hor_coe hA,rest]; congr 1; ring
  have e4 : moveLayer (-s.rest) (before s.rest) = before (0:ℝ) := by
    rw [moveLayer_before]; simp
  rw [e3,e4] at h1
  have h2 := le_mABot (l := s.offers J) (k := j) hA.good h1 (by rw [toPast_start]; exact hj)
  intro e
  rw [e] at h2
  exact absurd (le_bot_iff.mp h2) WithBot.coe_ne_bot

/-- A run, with or without the option, of slack at most B with a visit near the cut. -/
theorem long_control (hA : s.Admissible) {ρ W B K L δ η R : ℝ}
    (hr : s.Runs o J p c) (hs : s.best J - B ≤ c + p.reward) (hq : s.Runs none J q g)
    (h1 : ρ ≤ s.hor) (h2 : s.hor ≤ R)
    (hsite : (∀ k, |(s.list.site k:ℝ) - s.cut.2| ≤ R) ∧ |(s.list.j:ℝ) - s.cut.2| ≤ R)
    (hP : LongPaths s.axis o v ρ W B 8 K L δ η R) (hv : Visit p o (8*ρ) (K*W)) :
    Controlled p o v (8*ρ) (L*W) (L*B) (δ*ρ) (η*W) := by
  have hp := hr.1
  have hd : p.duration = s.hor := by
    rw [History.duration,hp.2.1,hp.2.2]
    change s.rest - -s.cut.1 = _
    rw [rest]
    ring
  refine hP (s.offers J).size (fun k => (s.offers J).site k - s.cut.2) (s.offers J).offer
    (fun k => ?_) p (by rw [hd]; exact h1) (by rw [hd]; exact h2)
    (by rw [hp.2.1]; change -s.cut.1 ≤ 0; linarith [hA.time.1])
    (by rw [hp.2.2]; exact (rest_pos hA).le) (competes hA hr hs (best_real hA hq)) hv
  change |(((s.offers J).site k - s.cut.2 : ℤ):ℝ)| ≤ R
  push_cast
  cases J
  · exact hsite.2
  · exact hsite.1 k

/-- The range hypothesis of `prefix_wrong`: a completion follows q from -3/2 on, so it
visits near the cut. -/
theorem range_follow (hA : s.Admissible) {ρ W B K L δ η R D₀ ξ : ℝ} (hρ : 0 < ρ)
    (hB : 0 ≤ B) (hξ : ξ ≤ 1) (hW : 0 ≤ W) (hL : L ≤ D₀) (h1 : ρ ≤ s.hor) (h2 : s.hor ≤ R)
    (hsite : (∀ k, |(s.list.site k:ℝ) - s.cut.2| ≤ R) ∧ |(s.list.j:ℝ) - s.cut.2| ≤ R)
    (hP : LongPaths s.axis none v ρ W B 8 K L δ η R)
    (hq : s.Runs none i q c) (q2 : q.On none (before (-(3/2*ρ))))
    (h3 : |(q.site (before (-(3/2*ρ))):ℝ)| ≤ K*W) {f : History} (hf : s.Runs none J f g)
    (hs : s.best J - ξ*B ≤ g + f.reward)
    (he : ∀ d ∈ Icc (before (-(3/2*ρ))) q.last, f.site d = q.site d) :
    ∀ d, f.On none d → |time d| ≤ 8*ρ → |(f.site d:ℝ)| ≤ D₀*W := by
  have h4 : ξ*B ≤ B := by nlinarith
  have hon : f.On none (before (-(3/2*ρ))) :=
    ⟨q2.1,by rw [hf.1.2.1,← hq.1.2.1]; exact q2.2.1,by rw [hf.1.2.2,← hq.1.2.2]; exact q2.2.2⟩
  have hC := long_control hA hf (by linarith) hf h1 h2 hsite hP
    ⟨_,hon,abs_le.mpr ⟨show -(8*ρ) ≤ -(3/2*ρ) by linarith,show -(3/2*ρ) ≤ 8*ρ by linarith⟩,by
      rw [nearSite,he _ ⟨le_rfl,q2.2.2⟩]
      exact h3⟩
  exact fun d hd ht => (hC.1 d hd ht).trans (mul_le_mul_of_nonneg_right hL hW)

end TetrominoDeposition.Exchange.Match
