/-
Le Chen. T:sh-order, I14b, I14c. One original of the bar under the tests
2 and R4, the windows of the common definitions, and the two conclusions of D3.
The bar form of a part of Exchange/MatchTarget and of Shells/LinesTarget.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.System
public import TetrominoDeposition.Sh.UprightMatchedTarget
public import TetrominoDeposition.Exchange.MatchTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Cell (AxisZ Copies Tag)
open Shells Exchange
open Shells.Variables (Scales)
open Shells.Lines (Datum Near)
open Exchange.Match (Bounds stripStart stripSpan)

/-- Test 1 of W1. -/
abbrev Tested (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales) (v r h R : ℝ) (X : AxisZ) :
    Prop := Matching.Tested E Φ S v r h R X

abbrev Admitted (E : Bounds) (Φ : Finset (ℝ × ℝ × ℝ)) (S : Scales) (v r D h R : ℝ)
    (Z : Copies) : Prop := Matching.Admitted E Φ S v r D h R Z

/-- Tests 2 and R4 for one original system, with all slacks at most τ b(r). -/
structure Original (S : Scales) (r D₀ ξ ξ' w τ R : ℝ) (s : System) : Prop where
  good : Able s
  room : 8*r ≤ s.cut.1 ∧ 8*r ≤ s.rest ∧ s.hor ≤ R
  sites : (∀ k, |(s.list.site k : ℝ) - s.cut.2| ≤ R) ∧ |(s.list.j : ℝ) - s.cut.2| ≤ R
  options : ∀ o ∈ sixOptions, ∀ (J : Bool) (p : History) (c : ℝ), s.Runs o J p c →
    c + pay p ≤ Windows.best s J + τ * S.B r
  meets : MeetsMany s r (S.W r) (S.B r) D₀ ξ ξ' w

/-- The first part of D3, in coordinates about the cut. -/
def Follows (S : Scales) (v a r d e s : ℝ) (l : Datum) (X : AxisZ) : Prop :=
  ∃ p : History, p.Across X none (before a) (before (a+d*r)) ∧
    p.start = round (S.W r*l.1) ∧ p.finish = round (S.W r*l.2.1) ∧
    Near S a r d e l p ∧ cost v p ≤ (-s+l.2.2+e)*S.B r

/-- The second part of D3. -/
def Single (S : Scales) (v a r d e s H : ℝ) {k : ℕ} (l : Fin k → Datum)
    (N : Set (ℝ × Tag)) (X : AxisZ) : Prop :=
  ∀ p : History, p.Valid X none → before a ≤ p.first → p.last ≤ after (a+d*r) →
    (∃ q ∈ N, p.Uses q.1 q.2) → cost v p ≤ (-s+H)*S.B r →
      time p.first ≤ a+e*r ∧ a+(d-e)*r ≤ time p.last ∧
        ∃ i, Near S a r d e (l i) p ∧ (-s+(l i).2.2-e)*S.B r ≤ cost v p

lemma tube_near {S : Scales} {v r d D a e : ℝ} {l : Datum} {p : History} :
    (⟨S,v,r,d,D,a,0⟩ : Crossing.Strip).tube l e p ↔ Near S a r d e l p := by
  refine forall₂_congr fun c _ => ?_
  rw [Int.cast_zero,sub_zero]

theorem succeeds_split {S : Scales} {v r d D a e σ H : ℝ} (hd : 0 < d) {k : ℕ}
    {l : Fin k → Datum} {U : Set (ℝ × Tag)} {Y : AxisZ}
    (h : (⟨S,v,r,d,D,a,0⟩ : Crossing.Strip).succeeds l e σ H U Y) :
    (∀ i, Follows S v a r d e σ (l i) Y) ∧ Single S v a r d e σ H l U Y := by
  constructor
  · intro i
    obtain ⟨p,hp,h1,h2,h3,h4⟩ := h.1 i
    refine ⟨p,hp,h1.trans ?_,h2.trans ?_,tube_near.mp h3,h4⟩
    · simp [Crossing.Strip.site,Datum.at]
    · simp [Crossing.Strip.site,Datum.at,div_self hd.ne']
  · intro p hp h1 h2 h3 h4
    obtain ⟨g1,g2,i,g3,g4⟩ := h.2 p hp ⟨h1,h2⟩ h3 h4
    exact ⟨g1,g2,i,tube_near.mp g3,g4⟩

end TetrominoDeposition.Sh.Upright.MatchPort
