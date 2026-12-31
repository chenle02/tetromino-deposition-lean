/-
Le Chen. A part of the proof: `Exchange/MatchChoice` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchBoxSize
public import TetrominoDeposition.Exchange.MatchChoice
public import TetrominoDeposition.Mix.CutMatchJoinTarget
public import TetrominoDeposition.Exchange.MatchJoinTarget
public import TetrominoDeposition.Shells.Tilted.OneInterval

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Set Function
open Cell (Tag Copies fillAt)
open Shells Shells.Variables Shells.Lines

namespace Radii

variable {E : Bounds} (c : Radii E)

end Radii

namespace Radii.Wide

variable {E : Bounds} {c : Radii E} {ξ : ℝ} (f : c.Wide ξ)

end Radii.Wide

namespace Radii.Wide.Fine

variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} (g : f.Fine ξ')

end Radii.Wide.Fine

namespace Radii.Wide.Fine.Last

variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} (a : g.Last)

end Radii.Wide.Fine.Last

/-- The widths that all steps need: W exceeds a fixed number. -/
structure Sizes {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} (g : f.Fine ξ')
    (S : Spans) (r : ℝ) : Prop where
  r_pos : 0 < r
  B_pos : 0 < S.B r
  one : 1 ≤ S.W r
  window : 1 ≤ f.w/10*S.W r
  lines : 8 ≤ f.δs*S.W r
  middle : 8 ≤ E.d c.K 1 g.η*S.W r
  through : 8 ≤ E.d c.K 1 f.ηc*S.W r

/-- They hold as soon as W exceeds one number, which depends on the constants only. -/
theorem sizes {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} (g : f.Fine ξ') :
    ∃ T : ℝ, ∀ (S : Spans) (r : ℝ), 0 < r → 0 < S.B r → T ≤ S.W r → Sizes g S r := by
  have p1 : 0 < f.w/10 := by linarith [f.pos]
  have p2 := f.δs_pos
  have p3 := E.d_pos c.K_one (le_refl (1:ℝ)) g.pos
  have p4 := E.d_pos c.K_one (le_refl (1:ℝ)) f.posc
  refine ⟨1+1/(f.w/10)+8/f.δs+8/E.d c.K 1 g.η+8/E.d c.K 1 f.ηc,fun S r h1 h2 h3 => ?_⟩
  have q1 : 0 < 1/(f.w/10) := by positivity
  have q2 : 0 < 8/f.δs := by positivity
  have q3 : 0 < 8/E.d c.K 1 g.η := by positivity
  have q4 : 0 < 8/E.d c.K 1 f.ηc := by positivity
  exact ⟨h1,h2,by linarith,(div_le_iff₀' p1).mp (by linarith),
    (div_le_iff₀' p2).mp (by linarith),(div_le_iff₀' p3).mp (by linarith),
    (div_le_iff₀' p4).mp (by linarith)⟩

/-- The joining at one choice of the constants and one radius r: the lines l are found from the two
original systems, before the change and the filling. The saving is the sum of the four σ i. -/
def Joined (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Spans)
    (v Dc D₀ D ξ ξ' w h τ δ Hc e r : ℝ) (σ : Fin 4 → ℝ) : Prop :=
  ∀ (Z : Copies) (L R : ℝ) (s : Bool → System), (∀ k, RegularAxis (side k Z)) →
    0 < L → 5*L ≤ τ * S.B r →
    (∀ k, (s k).axis = side k Z ∧ Original S r D₀ ξ ξ' w τ R (s k)) →
    Admitted E Φ S v r D h R Z →
  ∃ l : ∀ i : Fin 4, Bool → Fin (stripLines i) → Datum,
    (∀ i m, Allowed Dc δ (stripSpan i) (l i m)) ∧
  ∀ (Z' f : Copies) (pts : Bool → Set (ℝ × Tag)), Added S r D pts Z Z' →
    Admitted E Φ S v r D h R (fillAt (hole S r D h) Z f) →
    Lined S v r D e Hc σ pts l (fillAt (hole S r D h) Z' f) →
    ∀ (k k' : Bool) (t : System), t.Admissible →
      t.hor = (s k).hor → t.list = (s k).list → t.cut = (s k).cut →
      t.axis = assigned S r D (fillAt (hole S r D h) Z' f) k k' →
      Agrees (windows S r D h w) L (s k') t ∧
        ∀ J, |t.best J - (s k).best J - (∑ i, σ i) * S.B r| ≤ S.B r

end TetrominoDeposition.Mix.CutMatching
