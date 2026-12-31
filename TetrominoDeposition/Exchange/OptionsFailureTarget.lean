/-
Le Chen. The join J2, the part for one realization. A failure of the meetings around the
cut, for any admissible axis, is a failure of two near-maximal paths on the slab [0,N]. After
this step the axis of the system plays no part. Book, Chapter 16. A lemma of the proof of
P:tt-many, not a statement.
-/
module

public import TetrominoDeposition.Exchange.OptionsManyTarget
public import TetrominoDeposition.Exchange.OptionsFaces
public import TetrominoDeposition.Exchange.OptionsChildTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells

/-- The time t of the axis is the time t + s.cut.1 of the slab, and its site i the site
i + s.cut.2. The two paths have the slack of the test that fails, ξ b for the meetings and
ξ' b for the separation at the cut. -/
def FailureSupply : Prop :=
  ∀ (s : System) (Y : AxisZ) (r W b D₀ ξ ξ' w₀ : ℝ),
    s.Admissible → Shifted s.counts s.bits s.hor.toNNReal Y →
    0 < r → 8*r < s.cut.1 → 8*r < s.rest → ¬ s.MeetsMany r W b D₀ ξ ξ' w₀ →
    ∃ (J : Bool) (p q : History) (e : ℝ),
      Contender (Count.whole s.hor Y) (Count.price (rewards s.list) J) e p ∧
      Contender (Count.whole s.hor Y) (Count.price (rewards s.list) J) e q ∧
      StaysIn (s.cut.1-8*r) (16*r) s.cut.2 (D₀*W) p ∧
      StaysIn (s.cut.1-8*r) (16*r) s.cut.2 (D₀*W) q ∧
      ((e = ξ*b ∧ ∃ x : ℝ, s.cut.1-4*r ≤ x ∧ x+r/16 ≤ s.cut.1+4*r ∧
          ∀ c, time c ∈ Ioo x (x+r/16) → ¬ p.MeetsAt q none c) ∨
        (e = ξ'*b ∧ ∃ c, p.On none c ∧ q.On none c ∧ time c = s.cut.1 ∧
          w₀*W/10 < |(p.site c:ℝ) - q.site c|))

end TetrominoDeposition.Exchange
