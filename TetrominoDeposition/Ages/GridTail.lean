/-
Le Chen. Translating the remaining suffix grid after a crossing. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GridStepMesh
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

def gridTail (G : Finset ℝ) (p : ℝ) : Finset ℝ :=
  (G.filter (p ≤ ·)).image (· - p)

variable {G : Finset ℝ} {p s t e : ℝ}

lemma mem_gridTail : s ∈ gridTail G p ↔ 0 ≤ s ∧ p+s ∈ G := by
  rw [gridTail, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hq, hpq⟩ := Finset.mem_filter.mp hq
    rw [show p+(q-p) = q by linarith]
    exact ⟨sub_nonneg.mpr hpq, hq⟩
  · rintro ⟨hs, h⟩
    exact ⟨p+s, Finset.mem_filter.mpr ⟨h, le_add_of_nonneg_right hs⟩, add_sub_cancel_left _ _⟩

lemma zero_mem_gridTail : 0 ∈ gridTail G p ↔ p ∈ G := by
  simp only [mem_gridTail, le_refl, add_zero, true_and]

lemma gridTail_card_lt (h₀ : 0 ∈ G) (hp : 0 < p) : (gridTail G p).card < G.card := by
  unfold gridTail
  refine Finset.card_image_le.trans_lt (Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩)
  exact fun h => hp.not_ge (Finset.mem_filter.mp (h h₀)).2

lemma gridTail_bounds (hG : ∀ q ∈ G, q ∈ Icc 0 e) (p : ℝ) :
    ∀ s ∈ gridTail G p, s ∈ Icc 0 (e-p) := by
  intro s h
  obtain ⟨hs, hps⟩ := mem_gridTail.mp h
  exact ⟨hs, by linarith only [(hG _ hps).2]⟩

lemma GridStep.of_gridTail (h : GridStep (gridTail G p) s t) : GridStep G (p+s) (p+t) := by
  obtain ⟨hs, hps⟩ := mem_gridTail.mp h.left
  refine ⟨hps, (mem_gridTail.mp h.right).2, add_le_add_right h.le p, ?_⟩
  intro q hq hsq
  have hmem : q-p ∈ gridTail G p := by
    rw [mem_gridTail, show p+(q-p) = q by linarith]
    exact ⟨by linarith only [hs, hsq], hq⟩
  linarith only [h.gap _ hmem (by linarith only [hsq])]

lemma gridTail_step (G : Finset ℝ) (p : ℝ) :
    ∀ s t, GridStep (gridTail G p) s t → GridStep G (p+s) (p+t) :=
  fun _ _ h => h.of_gridTail

/-- The greatest strictly earlier grid point exists because zero is available. -/
lemma gridStep_prev (h₀ : 0 ∈ G) (hpG : p ∈ G) (hp : 0 < p) :
    ∃ s < p, GridStep G s p := by
  let A := G.filter (· < p)
  have hA : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h₀, hp⟩⟩
  obtain ⟨hs, hsp⟩ := Finset.mem_filter.mp (A.max'_mem hA)
  refine ⟨A.max' hA, hsp, hs, hpG, hsp.le, ?_⟩
  intro q hq hsq
  exact le_of_not_gt fun h => hsq.not_ge (A.le_max' q (Finset.mem_filter.mpr ⟨hq, h⟩))

end TetrominoDeposition.Ages.Diagram
