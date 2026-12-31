/- Le Chen. Selecting the ten common tests for witnesses, joins and fillings. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Allowed

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Graphical Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)
variable {X : AxisZ}

structure Triple (E : Bounds) (S : Scales) (v r h R K A η : ℝ) (X : AxisZ) : Prop where
  paths : BoundedPaths X v r (S.W r) (S.B r) 8 K A (E.bound K A) (E.d K A η) η
  conn : Connections X v r (S.W r) (S.B r) 8 K (1/16) (E.bound K A) (E.d K A η) η
  long : LongPaths X v r (S.W r) (S.B r) 8 K (E.bound K A) (E.d K A η) η R
  returns : Returns X v r (S.W r) (S.B r) K h η

lemma triple {E : Bounds} {Φ : Finset (ℝ × ℝ × ℝ)} {S : Scales} {v r h R : ℝ}
    (H : Tested E Φ S v r h R X) (hr : 0 ≤ r) (hW : 0 ≤ S.W r) {K A η : ℝ}
    (hφ : (K,A,η) ∈ Φ) : Triple E S v r h R K A η X := by
  obtain ⟨h1,h2,h3,h4⟩ := H _ hφ
  have hd := E.d_le K A η
  have hm := mul_le_mul_of_nonneg_right hd hr
  have hw := mul_le_mul_of_nonneg_right hd hW
  have weaken (p : History) (hc : Controlled p v (8*r) (E.bound K A*S.W r)
      (E.bound K A*S.B r) (E.δ K A η*r) (η*S.W r)) :
      Controlled p v (8*r) (E.bound K A*S.W r) (E.bound K A*S.B r) (E.d K A η*r)
        (η*S.W r) :=
    ⟨hc.1,fun a b ha hb hl h₁ h₂ =>
      let q := hc.2 a b ha hb hl h₁ h₂
      ⟨q.1,fun e => q.2 (e.trans hm)⟩⟩
  refine ⟨?_,?_,?_,h4⟩
  · intro p hp ha hb hn
    obtain ⟨l,y,z⟩ := h1 p hp ha hb hn
    exact ⟨l,fun e => y (e.trans hm),fun e => weaken _ (z e)⟩
  · intro a b i j h
    obtain ⟨l,y⟩ := h2 a b i j h
    exact ⟨l,fun a' b' i' j' h' p q u v => y a' b' i' j' h' (p.trans hm)
      (q.trans hm) (u.trans hw) (v.trans hw)⟩
  exact fun p h₁ h₂ h₃ h₄ h₅ h₆ h₇ => weaken p (h3 p h₁ h₂ h₃ h₄ h₅ h₆ h₇)

structure AllPass {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} (g : f.Fine ξ')
    (S : Scales) (v r D h R : ℝ) (X : AxisZ) : Prop where
  witness : Triple E S v r h R 1 1 1 X
  offsets : Triple E S v r h R c.K₁ 1 f.η₁ X
  window : Triple E S v r h R c.K 1 f.ηc X
  motion : Triple E S v r h R c.K 1 g.η' X
  carry : Triple E S v r h R c.K c.A₂ 1 X
  middle : Triple E S v r h R c.K 1 g.η X
  between : Triple E S v r h R c.K₀ 1 1 X
  joins : Triple E S v r h R c.K₀ c.A₀ g.η₀ X
  visits : Triple E S v r h R (c.L₀+2) 1 1 X
  box : Triple E S v r h R (D+2) 1 1 X

theorem all_pass {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'}
    {S : Scales} {v r D h R : ℝ} (H : Tested E (g.tests D) S v r h R X) (hr : 0 ≤ r)
    (hW : 0 ≤ S.W r) : AllPass g S v r D h R X := by
  constructor <;> refine triple H hr hW ?_ <;>
    simp only [Radii.Wide.Fine.tests,Finset.mem_insert,Finset.mem_singleton,true_or,or_true]

end TetrominoDeposition.Sh.SquareMatch.Join
