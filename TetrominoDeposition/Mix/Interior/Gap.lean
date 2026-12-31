/-
Le Chen. Proof: L:mix-a57 for two independent copies, from the cover. A
site is close to a middle site of the second copy with small probability, by averaging over
the translates of that copy; then sum over the intervals that cover the first copy. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Interior.Setting
import TetrominoDeposition.Shells.Interior.Separation

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Interior

open Ages (Diagram)
open Shells
open Shells.Interior (Covered Mid Near sep_small sep_single sep_product sep_section near_reads
  sepHit)

universe v

/-- **L:mix-a57**, two independent copies. -/
theorem middleGapSupply : MiddleGapSupply.{v} := by
  intro hscale hcover K δ hK hδ
  obtain ⟨M, hM⟩ := hcover K (δ/2) hK (half_pos hδ)
  obtain ⟨η, hη, he⟩ := sep_small M (half_pos hδ)
  obtain ⟨M', hM'⟩ := hcover (K+1) (η/2) (by linarith) (half_pos hη)
  obtain ⟨u, hu, hu'⟩ := sep_small M' (half_pos hη)
  obtain ⟨h, hh, h9⟩ : ∃ h : ℝ, 0 < h ∧ 9*h = u := ⟨u/9, by positivity, by ring⟩
  obtain ⟨b₁, t₁, hb₁, ht₁, h₁⟩ := hM h hh
  obtain ⟨b₂, t₂, hb₂, -, h₂⟩ := hM' h hh
  obtain ⟨t₃, -, h₃⟩ := large_scale hscale (max 1 (1/h))
  have hb : 0 < min b₁ b₂ := lt_min hb₁ hb₂
  refine ⟨h, min b₁ b₂, max t₁ (max t₂ t₃), hh, hb, ht₁.trans (le_max_left _ _), ?_⟩
  intro S _ X t A ht hA a y
  obtain ⟨D⟩ := film_data X
  have hR := h₃ S X t A ((le_max_right _ _).trans ((le_max_right _ _).trans ht)) hA
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hR
  have hW : 0 < A^2 := by positivity
  have hw : 1 ≤ h*A^2 := by
    have := (div_le_iff₀' hh).1 ((le_max_right _ _).trans hR)
    nlinarith
  obtain ⟨E, hE, hu₁⟩ := h₁ S X t A ((le_max_left _ _).trans ht) hA _ ⟨hb, min_le_left _ _⟩ a y
  obtain ⟨F, hF, hu₂⟩ := h₂ S X t A ((le_max_left _ _).trans ((le_max_right _ _).trans ht)) hA _
    ⟨hb, min_le_right _ _⟩ a y
  rw [add_mul, one_mul] at hF
  rw [← D.law_eq] at hu₁ hu₂ ⊢
  have hsite : ∀ z B, Reads (sepHit a (t / X.α) y (K*A^2) (min b₁ b₂ * (A / X.d)) (h*A^2) z) B →
      D.data.μ.real B ≤ η := by
    intro z B hB
    refine (sep_single D.data D.space hW hw hF hB).trans ?_
    rw [h9]
    linarith
  obtain ⟨B, hB, -⟩ := near_reads a (t / X.α) y (K*A^2) (min b₁ b₂ * (A / X.d)) (h*A^2)
  refine ⟨B, hB, (sep_product D.data hB.1 hE.1 (mul_nonneg (Nat.cast_nonneg M) hη.le) ?_).trans
    (by linarith)⟩
  intro Y hY hx
  exact sep_section D.data hB hsite hY (not_not.mp (mt (hE.2 _ hY).mpr hx))

end TetrominoDeposition.Mix.Interior
