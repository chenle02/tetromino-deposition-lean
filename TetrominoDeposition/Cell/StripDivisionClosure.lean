/-
Le Chen. Bound the energy of a single division. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripDivisionProjection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripDivision

theorem stripDivision : StripDivision := by
  intro D C₀ hd hc₀
  obtain ⟨c,hc,clip⟩ := clipTranslations.{0} D hd
  let C := max (max c D) (7*C₀)
  have hcc : c ≤ C := (le_max_left c D).trans (le_max_left _ _)
  have hdc : D ≤ C := (le_max_right c D).trans (le_max_left _ _)
  have h₀ : 7*C₀ ≤ C := le_max_right _ _
  have hC := hc.trans hcc
  refine ⟨total C,by unfold total; nlinarith,?_⟩
  filter_upwards [visit_cost,eventually_ge_atTop (0:ℝ)] with H cost h0
  intro A R j n W L K T s l hT hj hn ht hs hna hjn hL hK α ρ _ hρ v r u ν b
    m z q π S S₁ M w₀ w₁ B Y G X t a hz hq hπ hS hS₁ hB hratio hM hw hW hw₀
    hcut hm h₂ h₃ hp hb hshift hf
  obtain ⟨ha,har⟩ := scale h0
  have hr : 1 ≤ R := ha.trans har
  have hbp : 0 < B := mul_pos (pow_pos (zero_lt_one.trans_le ha) _) hS₁
  have hl := clip α Film ρ frames flags hρ T s l j n hT hj hn ht hs b u m z q A R π S B M
    W L hz hq ha hjn hπ hS hbp hB (cap hratio) hM
  dsimp only at hl
  rw [show (fun f => (frames f,marks (flags f))) = tape from record_tape] at hl
  obtain ⟨hu,h₁,_,h₂',hi,h₃'⟩ := hl hm h₂
    (fun i h => (independent hρ (hp i h)).1)
    (fun i h k hk => (independent hρ (hb i h k hk)).2) hshift
  simp only [← tape_eq] at hi
  obtain ⟨F,hf,hf',hpart⟩ := hf
  obtain ⟨d,h₄,h₅⟩ := retained cost hρ ht hs hna hjn hL hK hr hC hdc h₀ hπ.le hS.le
    hS₁ hbp.le hB hw hW hw₀ hcut hf hf' hpart hm.1
    (h₃.trans (by gcongr))
    (fun i => (hi i.val i.isLt).1.trans (by gcongr))
    (fun i => (le_add_of_nonneg_left measureReal_nonneg).trans
      ((hi i.val i.isLt).2.trans (by gcongr)))
    (fun i k => hb i.val i.isLt k.val k.isLt)
    (fun i k => by
      obtain ⟨_,_,_,_,h₁',hu'⟩ := hu i.val i.isLt k.val k.isLt
      exact h₁'.trans (hu'.trans (by gcongr)))
  rw [StripDivision.project hρ hT hj hn ht hs u b m z q hm.1]
  exact (sum_bound h₁ h₂' h₃' h₄ h₅).trans (budget ha har hπ hS hc hcc hjn hratio)

end TetrominoDeposition.Cell
