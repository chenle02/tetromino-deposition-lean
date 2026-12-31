/- Le Chen. I2, L:sh-i2. Adapted from Sh/RayExclude/Closure for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.RayExclude.Lists
public import TetrominoDeposition.Mix.ZeroExclude.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Sh.Upright.Equilibrium

open RayExclude
open Mix.ZeroExclude (piece_of_failure weights)

universe u

/-- **D3.** The rays, from the growth clause and the interface. -/
theorem barRayExclusion : BarRayExclusion.{u} := by
  intro hI face Ω _ P _ N h
  obtain ⟨g, hg⟩ := speed_exists hI.2.1
  have hb := anchorBondMoment_of pathMaxima scoreMaxima hI.2.1
  have e₀ : Growth.speed P N = g := (hg Ω P N h).1
  have lip := (hg Ω P N h).2.2.2.2.2.2.1
  by_contra hf
  obtain ⟨l, r, b, ν, η, w, hl, hr⟩ :=
    piece_of_failure (e₀ ▸ Equilibrium.speed_continuous lip) hf
  obtain ⟨ht, hp⟩ := face Ω P N h l r b ν η w
  have hη := w.pos
  have hlr : l ≤ r := by linarith [w.left, w.right]
  have line (θ : ℝ) (hθ : |θ| ≤ η) :
      Growth.speed P N (b + θ) = Growth.speed P N b + ν * θ := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hθ
    rw [w.line _ ⟨by linarith [w.left], by linarith [w.right]⟩]
    ring
  obtain ⟨μ, hμ, gμ⟩ := slope_attained (e := l) pathMaxima scoreMaxima hb hg (e₀ ▸ hl)
  obtain ⟨μ', hμ', gμ'⟩ := slope_attained (e := r) pathMaxima scoreMaxima hb hg (e₀ ▸ hr)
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
    RayExclude.cost h hη ht hp line pot pot' hA hε hδ
  have G : 0 ≤ 4 * Growth.speed P N b + 2 * |b| :=
    (integral_nonneg fun _ => abs_nonneg _).trans (score_bond h b 0 0).2
  exact no_piece h hη hp dear (RayExclude.point h hη ht hp dear G fun T i => score_bond h b T i)

end TetrominoDeposition.Sh.Upright.Equilibrium
