/-
Le Chen. F12c path-certificate consumer form: the consumed launch keys of a
route form a DisjCert.Cert certificate on any containing window (s0, t], and
two routes with disjoint consumed key sets witness the disjoint-certificate
event of PowerDisjoint.
-/
module

public import TetrominoDeposition.Cell.PowerDisjointTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical

namespace DisjCert

/-- `UsedKeys S y w cs x q` at route base time `s`: `S` is a finite set of consumed
launch keys (site, launch index on counts n) of a route with these parameters and
window `w`. Constructors mirror `Route.stop` and `Route.step`. -/
inductive UsedKeys (n : Counts) (b : Marks) (s : Time) :
    (S : Finset Key) → (y : ℤ) → (w : Set Time) → (cs : List ℤ) → (x : ℤ) → (q : ℤ) → Prop
  | stop {x w} (none : ∀ u ∈ w, ¬ cover n b x u) :
      UsedKeys n b s ∅ x w [] x 0
  | step {x w u a g c rest y z S} (hu : u ∈ w) (fire : fires n b a u g)
      (hit : x - a ∈ footprint g) (last : ∀ v ∈ w, cover n b x v → v ≤ u)
      (read : c ∈ readers g)
      (hS : UsedKeys n b s S (a + c) (Ioo s u) rest y z) :
      UsedKeys n b s (insert (a, leftLim (n a) u) S) x w (c :: rest) y
        (Graphical.weight g (x - a) c + z)

end DisjCert

/-- (1) Used keys of a route on window `w ⊆ Ioc s₀ t` (with `s₀ ≤ s`) form a
certificate on `(s₀, t]` for reward threshold `z ≤ q`, on `good n`. -/
def RouteUsedCert : Prop :=
  ∀ (n : Counts) (bm : Bits) (_hn : good n)
    (s₀ s t : Time) (_hs₀s : s₀ ≤ s) (w : Set Time) (_hw : w ⊆ Ioc s₀ t)
    (y x : ℤ) (cs : List ℤ) (q z : ℤ) (S : Finset Key)
    (_hU : DisjCert.UsedKeys n (marks bm) s S y w cs x q)
    (_hz : z ≤ q),
    DisjCert.Cert n bm y s₀ t z S

/-- (3') Two routes with disjoint used key sets on windows `w₁ ⊆ Ioc c₁ t₁` and
`w₂ ⊆ Ioc c₂ t₂` (with `c₁ ≤ s₁`, `c₂ ≤ s₂`) witness the disjoint-certificate
existential of `PowerDisjoint` on those `(c_j, t_j]` windows. -/
def TwoRouteDisjointCert : Prop :=
  ∀ (n : Counts) (bm : Bits) (_hn : good n)
    (c₁ s₁ t₁ c₂ s₂ t₂ : Time) (_hc₁s₁ : c₁ ≤ s₁) (_hc₂s₂ : c₂ ≤ s₂)
    (w₁ w₂ : Set Time) (_hw₁ : w₁ ⊆ Ioc c₁ t₁) (_hw₂ : w₂ ⊆ Ioc c₂ t₂)
    (y₁ x₁ y₂ x₂ : ℤ) (cs₁ cs₂ : List ℤ) (q₁ z₁ q₂ z₂ : ℤ)
    (S₁ S₂ : Finset Key)
    (_hU₁ : DisjCert.UsedKeys n (marks bm) s₁ S₁ y₁ w₁ cs₁ x₁ q₁)
    (_hU₂ : DisjCert.UsedKeys n (marks bm) s₂ S₂ y₂ w₂ cs₂ x₂ q₂)
    (_hz₁ : z₁ ≤ q₁) (_hz₂ : z₂ ≤ q₂) (_hd : Disjoint S₁ S₂),
    ∃ (T₁ T₂ : Finset Key), Disjoint T₁ T₂ ∧
      DisjCert.Cert n bm y₁ c₁ t₁ z₁ T₁ ∧ DisjCert.Cert n bm y₂ c₂ t₂ z₂ T₂

end TetrominoDeposition.Cell
