/-
Le Chen. P:sh-mixed, Chapter 20.
We subtract the comparison for a single starting point to cancel a common term. In this step we
follow the draft KPZ scaling for ballistic deposition directed by James Stephens, which relates it
to A conditional mean test for the directed landscape, a manuscript of the
FPP-fluctuations project.
-/
module

public import TetrominoDeposition.Sh.AnchorMixedTransferTarget
public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory

namespace TetrominoDeposition.Sh
open Shells.Variables (Scales)

universe u

/-- Identify the two inverse scales on positive times. The lower power
from II and the exponents from M1 can then be applied to the given law. -/
theorem anchorMixed (q10 : AnchorInverseScale.{u})
    (ii : ∀ g : ℝ → ℝ, FlatComparison.Speed.{u} g → ∃ S : Scales, S.Physical g)
    (m1 : AnchorFlatMixed.{u}) (m2 : AnchorMixedTransfer.{u}) : AnchorMixed.{u} := by
  obtain ⟨g,b,hb,_,_,_,_,_,_,_,_,_,_,_,_,he⟩ := q10
  have hg : FlatComparison.Speed.{u} g := fun Ω _ P _ N hN => (he Ω P N hN).1
  obtain ⟨S,hS⟩ := ii g hg
  have eq : ∀ t : ℝ, 0 < t → S.B t = b t :=
    fun t ht => (hb.1 t ht).2.2 _ (hS.pos t ht) (hS.inverse t ht)
  have low : ∀ s t : ℝ, S.t₀ ≤ s → s ≤ t → (t / s) ^ S.a / S.R ≤ b t / b s := by
    intro s t hs ht
    have hs' : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans hS.t₀_ge hs)
    rw [← eq t (lt_of_lt_of_le hs' ht), ← eq s hs']
    exact (hS.ratios s t hs ht).1
  obtain ⟨a,ζ,σx,ha,hζ,hζ',hx,hflat⟩ := m1 g b hg hb
  intro σ hσ hp
  exact ⟨_,m2 g b hg hb S.a S.R S.t₀ hS.a_pos hS.R_ge hS.t₀_ge low
    a ζ σx ha hζ hζ' hx hflat σ hσ hp⟩

end TetrominoDeposition.Sh
