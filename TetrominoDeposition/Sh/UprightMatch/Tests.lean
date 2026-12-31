/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchTests.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Exchange.MatchChoice
public import TetrominoDeposition.Sh.UprightMatch.Join

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

variable {X : AxisZ} {o : ZeroOption}

lemma connections_mono {v r W B T K a L d d' η : ℝ} (h : Swaps.Connections X o v r W B T K a L d' η)
    (hr : 0 ≤ r) (hW : 0 ≤ W) (hd : d ≤ d') : Swaps.Connections X o v r W B T K a L d η :=
  fun a c i y hs => ⟨(h a c i y hs).1,fun k a' c' i' y' hs' k' h1 h2 h3 h4 =>
    have e1 := mul_le_mul_of_nonneg_right hd hr
    have e2 := mul_le_mul_of_nonneg_right hd hW
    (h a c i y hs).2 k a' c' i' y' hs' k' (h1.trans e1) (h2.trans e1) (h3.trans e2)
      (h4.trans e2)⟩

lemma long_mono {v r W B T K L d d' η R : ℝ} (h : Swaps.LongPaths X o v r W B T K L d' η R)
    (hr : 0 ≤ r) (hd : d ≤ d') : Swaps.LongPaths X o v r W B T K L d η R :=
  fun m site offer h1 p h2 h3 h4 h5 h6 h7 =>
    controlled_mono (h m site offer h1 p h2 h3 h4 h5 h6 h7) (mul_le_mul_of_nonneg_right hd hr)

/-- The four tests at one triple, with the duration E.d. -/
structure Passes (E : Bounds) (S : Scales) (v r h R K A η : ℝ) (X : AxisZ) (o : ZeroOption) :
    Prop where
  paths : Swaps.BoundedPaths X o v r (S.W r) (S.B r) 8 K A (E.bound K A) (E.d K A η) η
  conn : Swaps.Connections X o v r (S.W r) (S.B r) 8 K (1/16) (E.bound K A) (E.d K A η) η
  long : Swaps.LongPaths X o v r (S.W r) (S.B r) 8 K (E.bound K A) (E.d K A η) η R
  returns : Swaps.Returns X o v r (S.W r) (S.B r) K h η

theorem Tested.passes {E : Bounds} {Φ : Finset (ℝ × ℝ × ℝ)} {S : Scales} {v r h R : ℝ}
    (H : Tested E Φ S v r h R X) (hr : 0 ≤ r) (hW : 0 ≤ S.W r) {K A η : ℝ}
    (hφ : (K,A,η) ∈ Φ) (o : ZeroOption) : Passes E S v r h R K A η X o := by
  obtain ⟨h1,h2,h3,h4⟩ := H o _ hφ
  have hd := E.d_le K A η
  exact ⟨bounded_mono h1 hr hd,connections_mono h2 hr hW hd,long_mono h3 hr hd,h4⟩

/-- A clock field that passes test 1 at all ten triples. -/
structure AllPass {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} (g : f.Fine ξ')
    (S : Scales) (v r D h R : ℝ) (X : AxisZ) (o : ZeroOption) : Prop where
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
    {S : Scales} {v r D h R : ℝ} (H : Tested E (g.tests D) S v r h R X) (hr : 0 ≤ r)
    (hW : 0 ≤ S.W r) (o : ZeroOption) : AllPass g S v r D h R X o := by
  constructor <;> refine H.passes hr hW ?_ o <;>
    simp only [Radii.Wide.Fine.tests,Finset.mem_insert,Finset.mem_singleton,true_or,or_true]

section Last

variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} (a : g.Last)
  {S : Scales} {r : ℝ}

/-- The conditions of `compared_changed` and `compared_same` that do not depend on the window:
the cost of the carried pieces, for two offsets p, q at most Dc in absolute value. -/
theorem last_carried (h1 : ξ ≤ 1) (h' : ξ' ≤ ξ) {p q : ℝ} (hp : |p| ≤ c.Dc) (hq : |q| ≤ c.Dc) :
    -p-q+(6*f.ηc+2*a.τ)+E.bound c.K 1 ≤ c.A₂ ∧
      -p-q+(6*g.η+2*a.τ)+E.bound c.K 1 ≤ c.A₂ := by
  have h2 := neg_le_of_abs_le hp; have h3 := neg_le_of_abs_le hq; have h4 := c.cost₂
  have h5 := f.errors; have h6 := g.small; have h7 := g.seven; have h8 := a.slack
  exact ⟨by linarith,by linarith⟩

/-- Their conditions at the window w, with the error ω. The motion is that of (K,1,η'). -/
theorem last_window (hz : Sizes g S r) {h : ℝ} (hh : h ≤ g.h₀) :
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
theorem last_zero (hz : Sizes g S r) {h : ℝ} (h0 : 0 < h) (hh : h ≤ g.h₀) :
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
theorem size_ranges {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'}
    {S : Scales} {r D : ℝ} (hz : Sizes g S r) (hD : c.D₁ ≤ D) :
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

end TetrominoDeposition.Sh.Upright.MatchPort
