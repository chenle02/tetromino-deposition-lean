/- Le Chen. The deterministic hypotheses of the one-radius probability argument. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Constants

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)

lemma large_enough {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} (g : f.Fine ξ')
    {V : ℝ → ℝ} {S : Scales} (hS : S.Physical V) :
    ∃ T : ℝ, ∀ r : ℝ, T ≤ r → S.t₀ ≤ r →
      Sizes g S r ∧ 1 ≤ g.η₀*S.B r ∧ 2 ≤ g.η₀*S.W r := by
  obtain ⟨t,ht⟩ := Match.sizes g hS
  obtain ⟨u,_,hu⟩ := Tilted.large_scale hS (1+2/g.η₀)
  refine ⟨max t u,fun r h₁ h₂ => ?_⟩
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
  have he := hu _ h₄
  have hn := g.pos₀
  have hb : 1 ≤ S.B r := by linarith [show 0 < 2/g.η₀ by positivity]
  have hw : S.B r ≤ S.W r := by
    change _ ≤ S.B r ^ 2
    nlinarith
  have hd := (div_le_iff₀' hn).mp (show 2/g.η₀ ≤ S.B r by linarith)
  exact ⟨ht _ h₃ h₂,by linarith,hd.trans (mul_le_mul_of_nonneg_left hw hn.le)⟩

theorem geometry (V : ℝ → ℝ) (S : Scales) (hS : S.Physical V) : Geometry S (V 0) := by
  intro E
  obtain ⟨c,hc⟩ := square_radii E
  refine ⟨c.Dc,c.D₀,c.D₁+4,c.two,c.one₀,by linarith [c.box.1],by linarith [c.box.2.1],?_⟩
  intro D hD ξ hξ h1
  have hd : 1 ≤ D := by linarith [c.one₀,c.box.1]
  obtain ⟨f⟩ := c.wide hξ
  refine ⟨f.w,⟨f.pos,f.quarter⟩,?_⟩
  intro ξ' hξ' h'
  obtain ⟨g,ht,hm⟩ := square_fine f hξ'
  let Φ := g.tests D ∪ originalTests E f.w
  have ht' : g.tests D ⊆ Φ := Finset.subset_union_left
  have ho : originalTests E f.w ⊆ Φ := Finset.subset_union_right
  have hp := E.pos 1 1 (f.w/4) le_rfl le_rfl (by linarith [f.pos])
  refine ⟨Φ,min g.h₀ (E.δ 1 1 (f.w/4)),?_,
    ⟨lt_min g.posh hp,(min_le_left _ _).trans_lt g.sixteenth⟩,?_⟩
  · intro φ he
    rcases Finset.mem_union.mp he with h|h
    · exact g.tests_pos (by linarith : c.D₁ ≤ D) φ h
    exact tests_ok E f.pos φ h
  intro h hh hl
  obtain ⟨hg,hu⟩ := le_min_iff.mp hl
  obtain ⟨a₀⟩ := g.last
  let a : g.Last := {a₀ with
    τ := min a₀.τ (slackLimit S E f.w)
    posτ := lt_min a₀.posτ (slack_pos hS E f.pos)
    slack := by linarith [a₀.slack,min_le_left a₀.τ (slackLimit S E f.w)] }
  have ha : a.τ ≤ slackLimit S E f.w := min_le_right _ _
  have hb : c.Dc+1 < high c D := by
    unfold high
    linarith [c.two,E.one_le (show 1 ≤ D+2 by linarith) (le_refl (1:ℝ))]
  have he : a.e < f.δs/20 := by
    nlinarith [a.apart,a.pose,c.two]
  obtain ⟨T,hT⟩ := large_enough g hS
  refine ⟨a.τ,a.posτ,originals hS hd ⟨f.pos,f.quarter⟩ ⟨hh,hg.trans_lt g.sixteenth⟩ hu ha ho,
    f.δs,high c D,a.e,f.δs_pos,by linarith [f.δs_quarter],hb,a.pose,he,T,?_⟩
  intro r htr hr σ hσ
  obtain ⟨hz,hbonus,hshift⟩ := hT r htr hr
  have F : Setup a S r D h σ Φ :=
    ⟨h1,h',hD,hc,ht,hm,hh,hg,hz,hbonus,hshift,hσ,ht'⟩
  exact F.reconstruct (V 0)

end TetrominoDeposition.Sh.SquareMatch.Join
