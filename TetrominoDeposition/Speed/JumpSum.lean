/-
Le Chen. A function of time that is constant away from a finite set of jump times, and whose
jumps are bounded, is bounded by the sum of the jump bounds. Used for the window sums of the
contraction. (M4a).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section

open Set
open scoped NNReal

namespace TetrominoDeposition.Speed

/-- Generic jump bound on `ℝ≥0`. `T` lists the jump times in `(s,t]`. -/
lemma jump_sum (F : ℝ≥0 → ℝ) (c : ℝ≥0 → ℝ) (s : ℝ≥0) :
    ∀ (T : Finset ℝ≥0) (t : ℝ≥0), s ≤ t → (∀ u ∈ T, s < u ∧ u ≤ t) →
    (∀ r r', s ≤ r → r ≤ r' → r' ≤ t → (∀ u ∈ T, ¬ (r < u ∧ u ≤ r')) → F r = F r') →
    (∀ u ∈ T, ∀ r, s ≤ r → r < u → (∀ v ∈ T, ¬ (r < v ∧ v < u)) → F u ≤ F r + c u) →
    F t ≤ F s + ∑ u ∈ T, c u := by
  intro T
  induction T using Finset.induction_on_max with
  | empty =>
    intro t hst _ hc _
    have := hc s t le_rfl hst le_rfl (by simp)
    simp [this]
  | insert a T hlt ih =>
    intro t hst hT hc hj
    have ha := hT a (Finset.mem_insert_self a T)
    have haT : a ∉ T := fun h => lt_irrefl a (hlt a h)
    -- a point strictly between the last earlier jump (or s) and a
    obtain ⟨r, hsr, hra, hfree⟩ : ∃ r, s ≤ r ∧ r < a ∧ ∀ v ∈ T, v ≤ r := by
      by_cases hTe : T.Nonempty
      · refine ⟨T.max' hTe, ?_, hlt _ (T.max'_mem hTe), fun v hv => T.le_max' v hv⟩
        exact (hT _ (Finset.mem_insert_of_mem (T.max'_mem hTe))).1.le
      · refine ⟨s, le_rfl, ha.1, fun v hv => (hTe ⟨v, hv⟩).elim⟩
    -- after a: constant up to t
    have hat : F a = F t := hc a t ha.1.le ha.2 le_rfl (by
      intro u hu ⟨h1, h2⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact lt_irrefl _ h1
      · exact lt_irrefl _ (h1.trans (hlt u hu)))
    -- the jump at a
    have hja : F a ≤ F r + c a := hj a (Finset.mem_insert_self a T) r hsr hra (by
      intro v hv ⟨h1, h2⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact lt_irrefl _ h2
      · exact absurd (hfree v hv) (not_le.mpr h1))
    -- before r: induction
    have hr : F r ≤ F s + ∑ u ∈ T, c u := ih r hsr
      (fun u hu => ⟨(hT u (Finset.mem_insert_of_mem hu)).1, hfree u hu⟩)
      (fun r₁ r₂ h1 h2 h3 hn => hc r₁ r₂ h1 h2 (h3.trans (hra.le.trans ha.2)) (by
        intro u hu ⟨k1, k2⟩
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact absurd (k2.trans h3) (not_le.mpr hra)
        · exact hn u hu ⟨k1, k2⟩))
      (fun u hu r' h1 h2 hn => hj u (Finset.mem_insert_of_mem hu) r' h1 h2 (by
        intro v hv ⟨k1, k2⟩
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact absurd (k2.trans (hlt u hu)) (lt_irrefl _)
        · exact hn v hv ⟨k1, k2⟩))
    rw [Finset.sum_insert haT, ← hat]
    linarith

end TetrominoDeposition.Speed
