/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium), part D3. With the interface of the rays,
every affine interval of the speed of the anchors lies in an affine ray. An interval in no ray
has two finite ends, and at both ends there is an invariant law. The argument is that of
`Mix.ZeroExclude.Closure`. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.RayExclude.Lists
public import TetrominoDeposition.Mix.ZeroExclude.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Sh

open RayExclude
open Mix.ZeroExclude (piece_of_failure weights)

universe u

/-- **D3.** The rays, from the growth clause and the interface. -/
theorem anchorRayExclusion : AnchorRayExclusion.{u} := by
  intro _ face Ω _ P _ N h
  obtain ⟨g, hg⟩ := anchorSpeeds.{u}
  have is : AnchorSpeedIs.{u} g := fun Ω _ P _ N h => (hg Ω P N h).1
  have e₀ : anchorSpeed P N = g := is Ω P N h
  have lip := (hg Ω P N h).2.2.2.2.2.2.1
  by_contra hf
  obtain ⟨l, r, b, ν, η, w, hl, hr⟩ :=
    piece_of_failure (e₀ ▸ Equilibrium.speed_continuous lip) hf
  obtain ⟨ht, hp⟩ := face Ω P N h l r b ν η w
  have hη := w.pos
  have hlr : l ≤ r := by linarith [w.left, w.right]
  have line (θ : ℝ) (hθ : |θ| ≤ η) :
      anchorSpeed P N (b + θ) = anchorSpeed P N b + ν * θ := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hθ
    rw [w.line _ ⟨by linarith [w.left], by linarith [w.right]⟩]
    ring
  obtain ⟨μ, hμ, gμ⟩ := anchorSlopeLaws.{u} g is l (e₀ ▸ hl)
  obtain ⟨μ', hμ', gμ'⟩ := anchorSlopeLaws.{u} g is r (e₀ ▸ hr)
  rw [← e₀] at gμ gμ'
  have e := potential_end h hμ gμ (w.line l ⟨le_rfl, hlr⟩)
  have e' := potential_end h hμ' gμ' (w.line r ⟨hlr, le_rfl⟩)
  have dl : l - b < 0 := by linarith [w.left]
  have dr : 0 < r - b := by linarith [w.right]
  obtain ⟨c₁, h₁, h₁', s₁⟩ := weights (z := η / 4) dl dr (by linarith) (by linarith [w.right])
  obtain ⟨c₂, h₂, h₂', s₂⟩ := weights (z := -(η / 4)) dl dr (by linarith [w.left]) (by linarith)
  have pot := e.combine e' h₁ h₁'
  have pot' := e.combine e' h₂ h₂'
  rw [s₁] at pot
  rw [s₂] at pot'
  have dear (A ε δ : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) (hδ : 0 < δ) :=
    cost h hη ht hp line pot pot' hA hε hδ
  have G : 0 ≤ 4 * anchorSpeed P N b + 2 * |b| :=
    (integral_nonneg fun _ => abs_nonneg _).trans (score_bond h b 0 0).2
  exact no_piece h hη hp dear (point h hη ht hp dear G fun T i => score_bond h b T i)

end TetrominoDeposition.Sh
