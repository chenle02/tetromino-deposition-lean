/-
Le Chen. A part of the proof. The joining proposition: the prescribed lines in the four
strips give the agreement of the arrays and the change of the best values. It has no
probability. This file has the statement only. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchChangesTarget

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Exchange.Match

open Cell (Tag Copies fillAt)
open Shells Shells.Variables Shells.Lines

/-- The changed copies Z' are Z with the launches pts, which lie inside the strips and the box. -/
structure Added (S : Scales) (r D : ℝ) (pts : Bool → Set (ℝ × Tag)) (Z Z' : Copies) : Prop where
  regular : ∀ k, RegularAxis (side k Z')
  finite : ∀ k, (pts k).Finite
  strip : ∀ k, ∀ q ∈ pts k, ∃ i, q.1 ∈ Ioo (stripStart r i) (stripStart r i+stripSpan i*r)
  box : ∀ k, ∀ q ∈ pts k, |(q.2.1 : ℝ)| < (D-1) * S.W r
  adds : ∀ k t z, Launch (side k Z') t z ↔ Launch (side k Z) t z ∨ (t,z) ∈ pts k

/-- In every assignment (k,k') of the copies Y the lines of the strips are followed, and a
path that uses an addition seen in a strip keeps to one of its lines. -/
def Lined (S : Scales) (v r D e Hc : ℝ) (σ : Fin 4 → ℝ) (pts : Bool → Set (ℝ × Tag))
    (l : ∀ i : Fin 4, Bool → Fin (stripLines i) → Datum) (Y : Copies) : Prop :=
  ∀ (k k' : Bool) (i : Fin 4),
    (∀ j, Follows S v (stripStart r i) r (stripSpan i) e (σ i) (l i (owner i k k') j)
      (assigned S r D Y k k')) ∧
    Lines.Single S v (stripStart r i) r (stripSpan i) e (σ i) Hc (l i (owner i k k'))
      {z ∈ seen S r D pts k k' |
        z.1 ∈ Ioo (stripStart r i) (stripStart r i+stripSpan i*r)} (assigned S r D Y k k')

/-- The constants come in the order of `Matching`. Those of the lines, δ, Hc and e, come after τ.
The lines l are found from the two original systems, before the change and the filling. The
saving is the sum of the four savings σ i. -/
def Joining (S : Scales) (v : ℝ) : Prop :=
  ∀ E : Bounds, ∃ Dc D₀ D₁ : ℝ, 2 ≤ Dc ∧ 1 ≤ D₀ ∧ D₀ ≤ D₁ ∧ Dc+2 < D₁ ∧ ∀ D, D₁ ≤ D →
  ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∃ w : ℝ, 0 < w ∧ w < 1/4 ∧
  ∀ ξ' : ℝ, 0 < ξ' → ξ' ≤ ξ → ∃ (Φ : Finset (ℝ × ℝ × ℝ)) (h₀ : ℝ),
    (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) ∧ 0 < h₀ ∧ h₀ < 1/16 ∧
  ∀ h : ℝ, 0 < h → h ≤ h₀ → ∃ τ : ℝ, 0 < τ ∧
  ∃ δ Hc e : ℝ, 0 < δ ∧ δ < 1 ∧ Dc+1 < Hc ∧ 0 < e ∧ e < δ/20 ∧
  ∃ r₁ : ℝ, ∀ r : ℝ, r₁ ≤ r → S.t₀ ≤ r → ∀ σ : Fin 4 → ℝ, (∀ i, 10*Hc ≤ σ i) →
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

/-- The joining proposition for all scales of the book. -/
def JoiningSupply : Prop :=
  ∀ (V : ℝ → ℝ) (S : Scales), S.Physical V → Joining S (V 0)

end TetrominoDeposition.Exchange.Match
