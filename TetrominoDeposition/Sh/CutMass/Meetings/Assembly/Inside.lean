/- Le Chen. V.2. A whole closed piece inside a missed open interval. Use
Shells.Selected.Cluster.piece and adapt Cluster.meets to the negative axis and the square
pre-faces. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Assembly.Sum
public import TetrominoDeposition.Shells.Selected.ClusterPiece
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Assembly

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

open CuttingPlanarity

variable {S : Scales} {T : Time} {A : Sources} {n : Counts}
  {m M : ℕ} {v s w r W H B h R : ℝ}

/-- The partition uses age j(mr). Its axis coordinate is j(mr)−T. -/
lemma meets (hB : 0 ≤ B) (hm : 0 < m) (hr : 0 < r)
    (hM : M*(m*r) = (T:ℝ)) (hh : 4*(m*r) ≤ h) (hs : s ≤ m*r)
    (hH : R * S.B (m*r) ≤ H) (hw : w ≤ W)
    (hcost : ∀ p, Near T A B n p → ∀ a b, p.On none a → p.On none b →
      s ≤ time b - time a → cost v (p.restrict a b) ≤ R * S.B (time b - time a))
    (hwide : ∀ p q, Near T A B n p → Near T A B n q → ∀ c, p.On none c →
      |(p.site c : ℝ) - q.site c| ≤ w)
    (havoid : ∀ j : ℕ, j < M → ∀ right, ¬Avoid v (j*(m*r)-T) r W H m T A right n) :
    MeetsOften T A h B n := by
  intro p hp hn right q hq x y hx hy hxy
  have hL := mul_pos (Nat.cast_pos.mpr hm) hr
  obtain ⟨j,hj,hl,hu⟩ := Selected.Cluster.piece hL hM hh hx hy hxy
  let a := j*(m*r)-(T:ℝ)
  let l := before a
  let u := before (a+m*r)
  have h₁ : pre T ≤ l := pre_mono (by unfold a; linarith only [hx,hl])
  have h₂ : l ≤ u := pre_mono (le_add_of_nonneg_right hL.le)
  have h₃ : u ≤ post 0 := by
    refine le_trans (b := pre 0) (pre_mono ?_) (pre_le_post _)
    simp only [NNReal.coe_zero,neg_zero]
    unfold a
    linarith only [hy,hu]
  have on (c : Layer) (hc : IsLayer none c) (hi : c ∈ Icc l u) : p.On none c :=
    on_path hp hc ⟨h₁.trans hi.1,hi.2.trans h₃⟩
  have hleft : IsLayer none l := .inl rfl
  have hright : IsLayer none u := .inl rfl
  have hnear : Near T A B n p := ⟨hp,hn⟩
  have hext : Near T A B n q := by
    obtain ⟨z,hz,hwin⟩ := hq.1.2
    have hz' : Vacancy.maximum n T A - z = 0 := sub_eq_zero.mpr hwin.csSup_eq
    exact ⟨hq.1.1,z,hz,hz'.ge,hz'.trans_le hB⟩
  by_contra hmiss
  apply havoid j hj right
  have hpath : path n l u (p.restrict l u) :=
    restrict_across hp.1 hleft hright ⟨hp.2.1.trans_le h₁,h₂,h₃.trans_eq hp.2.2.symm⟩
  refine ⟨q,p.restrict l u,hq,⟨hpath,?_,?_⟩,?_⟩
  · have he : time u - time l = m*r := add_sub_cancel_left _ _
    have hx' := hcost p hnear l u (on _ hleft ⟨le_rfl,h₂⟩) (on _ hright ⟨h₂,le_rfl⟩)
      (hs.trans_eq he.symm)
    rw [he] at hx'
    exact hx'.trans hH
  · intro i
    have hi : front a r i ∈ Icc l u := front_mem a hr i
    change |((p.restrict l u).site (front a r i) : ℝ) - q.site (front a r i)| ≤ W
    rw [site_piece hp.1.2.2.2.1 hi]
    exact (hwide p q hnear hext _ (on _ (.inl rfl) hi)).trans hw
  · intro c hc
    have hi : c ∈ Icc l u := hc.1.2
    have hl' : a ≤ time c := Prod.Lex.monotone_fst _ _ hi.1
    have hu' : time c ≤ a+m*r := Prod.Lex.monotone_fst _ _ hi.2
    unfold a at hl' hu'
    exact hmiss ⟨c,⟨by linarith only [hl,hl'],by linarith only [hu,hu']⟩,
      on c hc.1.1 hi,hc.2.1,(site_piece hp.1.2.2.2.1 hi).symm.trans hc.2.2⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Assembly
