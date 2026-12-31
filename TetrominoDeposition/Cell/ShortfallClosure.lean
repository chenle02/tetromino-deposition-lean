/-
Le Chen. A positive probability of a common shortfall with a free starting site. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Cell.ShortfallProduct
public import TetrominoDeposition.Cell.DeficitClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

open Shortfall

/-- L:tt-shortfall under the three moment estimates on the line. -/
theorem conditionalShortfall.{u} : ConditionalShortfall.{u} := by
  intro α hα B inputs
  obtain ⟨hB,c,C,t₀,hc,hC,hi⟩ := inputs
  let ρ := (c / (4*(8*C/c))) / 2
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hδ : 0 < c/16 := by positivity
  obtain ⟨d,hd,hsmall⟩ := choose_size hρ hδ hC
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hB.eventually (eventually_ge_atTop (max 1 (2/d))))
  let t₁ := max 1 (max t₀ T)
  refine ⟨c/16,t₁,fun D => ρ^(indices d D).card,hδ,lt_of_lt_of_le zero_lt_one
    (le_max_left ..),fun _ _ => pow_pos hρ _,?_⟩
  intro Ω _ P _ N M hm D hD t ht b I
  have ht' := (le_max_right 1 (max t₀ T)).trans ht
  have ht₀ := (le_max_left ..).trans ht'
  obtain ⟨hb,hb'⟩ := max_le_iff.mp (hT (t:ℝ) ((le_max_right ..).trans ht'))
  have hb₀ := zero_lt_one.trans_le hb
  obtain ⟨hn,hu,hl⟩ := Shortfall.size hd hb hb'
  apply product_bound hm hd hD hn hl hρ
  intro y
  obtain ⟨h₁,h₂,h₃,h₄,ho⟩ := hi Ω P N M hm t ht₀ y
  obtain ⟨_,_,hd'⟩ := scoreDeficit.{u} α hα 0 le_rfl
  have hmean := (hd' Ω P N M hm 0 (by simp) y t).2.1
  have hs := site hb₀ hc hC h₁ (sub_nonneg.mp hmean) h₂ h₃ h₄
  obtain ⟨hg,hg'⟩ := ho _ hn
  have he := fluctuation hb₀ hδ hC hsmall hu hg hg'
  rw [mul_comm (velocity _ _ _ _) (t:ℝ)]
  exact block hm t y (by simpa only [ρ,add_halves] using hs) he

end TetrominoDeposition.Cell
