/-
Le Chen. A part of the proof: `Exchange/MatchTests` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchTests
public import TetrominoDeposition.Mix.CutMatchRange
public import TetrominoDeposition.Mix.CutMatchChoice
public import TetrominoDeposition.Exchange.MatchChoice
public import TetrominoDeposition.Exchange.MatchJoin

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

variable {X : AxisZ} {o : ZeroOption}

/-- The four tests at one triple, with the duration E.d. -/
structure Passes (E : Bounds) (S : Spans) (v r h R K A η : ℝ) (X : AxisZ) (o : ZeroOption) :
    Prop where
  paths : BoundedPaths X o v r (S.W r) (S.B r) 8 K A (E.bound K A) (E.d K A η) η
  conn : Connections X o v r (S.W r) (S.B r) 8 K (1/16) (E.bound K A) (E.d K A η) η
  long : OfferedPaths X o v r (S.W r) (S.B r) 8 K (E.bound K A) (E.d K A η) η S.last R
  returns : Returns X o v r (S.W r) (S.B r) K h η

theorem Tested.passes {E : Bounds} {Φ : Finset (ℝ × ℝ × ℝ)} {S : Spans} {v r h R : ℝ}
    (H : Tested E Φ S v r h R X) (hr : 0 ≤ r) (hW : 0 ≤ S.W r) {K A η : ℝ}
    (hφ : (K,A,η) ∈ Φ) (o : ZeroOption) : Passes E S v r h R K A η X o := by
  obtain ⟨h1,h2,h3,h4⟩ := H o _ hφ
  have hd := E.d_le K A η
  exact ⟨bounded_mono h1 hr hd,connections_mono h2 hr hW hd,offered_mono h3 hr hd,h4⟩

/-- A clock field that passes test 1 at all ten triples. -/
structure AllPass {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} (g : f.Fine ξ')
    (S : Spans) (v r D h R : ℝ) (X : AxisZ) (o : ZeroOption) : Prop where
  witness : Passes E S v r h R 1 1 1 X o
  offsets : Passes E S v r h R c.K₁ 1 f.η₁ X o
  window : Passes E S v r h R c.K 1 f.ηc X o
  motion : Passes E S v r h R c.K 1 g.η' X o
  carry : Passes E S v r h R c.K c.A₂ 1 X o
  middle : Passes E S v r h R c.K 1 g.η X o
  between : Passes E S v r h R c.K₀ 1 1 X o
  joins : Passes E S v r h R c.K₀ c.A₀ g.η₀ X o
  visits : Passes E S v r h R (c.L₀+2) 1 1 X o
  box : Passes E S v r h R (D+2) 1 1 X o

theorem all_pass {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'}
    {S : Spans} {v r D h R : ℝ} (H : Tested E (g.tests D) S v r h R X) (hr : 0 ≤ r)
    (hW : 0 ≤ S.W r) (o : ZeroOption) : AllPass g S v r D h R X o := by
  constructor <;> refine H.passes hr hW ?_ o <;>
    simp only [Radii.Wide.Fine.tests,Finset.mem_insert,Finset.mem_singleton,true_or,or_true]

section Last

variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} (a : g.Last)
  {S : Spans} {r : ℝ}

/-- Their conditions at the window w, with the error ω. The motion is that of (K,1,η'). -/
theorem at_window (hz : Sizes g S r) {h : ℝ} (hh : h ≤ g.h₀) :
    2 ≤ E.d c.K 1 f.ηc*S.W r ∧ 1 ≤ c.K*S.W r ∧ f.w ≤ c.K ∧ h ≤ E.d c.K 1 f.ηc ∧
      h ≤ E.d c.K 1 g.η' ∧ g.η'*S.W r+1+f.w*S.W r ≤ E.d c.K 1 f.ηc*S.W r ∧
      4*a.e+6*f.ηc+2*a.τ ≤ a.ω ∧ 6*f.ηc+2*a.τ ≤ a.ω := by
  have hW : 0 ≤ S.W r := zero_le_one.trans hz.one
  have h1 := hz.through; have h2 := f.quarter; have h3 := c.K_one; have h4 := a.pose
  have h5 := mul_le_mul_of_nonneg_right g.movec hW
  have h6 := mul_le_mul_of_nonneg_right f.near hW
  refine ⟨by linarith,one_le_mul_of_one_le_of_one_le h3 hz.one,by linarith,
    hh.trans g.h_ηc,hh.trans g.h_η',by linarith,le_rfl,?_⟩
  unfold Radii.Wide.Fine.Last.ω
  linarith

/-- Their conditions at the site 0, the window radius 0, with the error ζ. -/
theorem at_zero (hz : Sizes g S r) {h : ℝ} (h0 : 0 < h) (hh : h ≤ g.h₀) :
    2 ≤ E.d c.K 1 g.η*S.W r ∧ (0:ℝ) ≤ c.K ∧ h ≤ E.d c.K 1 g.η ∧
      g.η'*S.W r+1+0*S.W r ≤ E.d c.K 1 g.η*S.W r ∧
      4*a.e+6*g.η+2*a.τ ≤ a.ζ ∧ 6*g.η+2*a.τ ≤ a.ζ := by
  have hW : 0 ≤ S.W r := zero_le_one.trans hz.one
  have h1 := hz.middle; have h3 := c.K_one; have h4 := a.pose; have h7 := g.h_η
  have h5 := mul_le_mul_of_nonneg_right g.move hW
  have h8 := g.seven; have h9 := a.slack; have h10 := g.posε
  unfold Radii.Wide.Fine.Last.ζ
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

end Last

/-- The ranges of the pieces in the box, for R' = D W. -/
theorem Sizes.ranges {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'}
    {S : Spans} {r D : ℝ} (hz : Sizes g S r) (hD : c.D₁ ≤ D) :
    c.L₀*S.W r < D*S.W r ∧ E.bound c.K c.A₂*S.W r < D*S.W r ∧ c.D₀*S.W r < D*S.W r ∧
      c.K ≤ D+2 ∧ D*S.W r+2 ≤ (D+2)*S.W r ∧ 2*c.L₀ < D := by
  have hW : 0 < S.W r := zero_lt_one.trans_le hz.one
  obtain ⟨b1,-,b3,-,-,b6⟩ := c.box
  have h1 : 0 < E.bound c.K c.A₂ := zero_lt_one.trans_le (E.one_le c.K_one c.A₂_one)
  have h2 := c.L₀_one
  have h3 : c.L₀ = E.bound c.K₀ c.A₀ := rfl
  have h4 := hz.one
  exact ⟨mul_lt_mul_of_pos_right (by linarith) hW,mul_lt_mul_of_pos_right (by linarith) hW,
    mul_lt_mul_of_pos_right (by linarith) hW,by linarith [c.tame.1],by linarith,by linarith⟩

end TetrominoDeposition.Mix.CutMatching
