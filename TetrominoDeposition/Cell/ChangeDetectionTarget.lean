/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.ExtraGainTarget
public import TetrominoDeposition.Cell.DescendantTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

namespace Competition

/-- Both ordinary searches can maximize via one site at this cut in
the word. Scores in this test use no initial prices. -/
def together (y : ℤ) (u : ℝ) (A B : List Letter) : Prop :=
  let f := B.foldr readRow (fun j => u*(j:ℝ))
  let H := A.foldr readRow f
  shared (applyPair (start y 0) A) f (H 0) (H y)

def turns (y : ℤ) (u : ℝ) (A : List Letter) (z : Letter) (B : List Letter) : Prop :=
  ¬ together y u A (z::B) ∧ together y u (A ++ [z]) B

def ordinaryRun (y : ℤ) (a : ℝ) (A : List Letter) : Race :=
  (A.map fun z => (some z.1,z.2)).foldl send (beginRace y a)

end Competition

/-- A common maximizing site at any split forces a unique first change
by that split. Its position does not use the price or the extra launches.
The gain clause applies to any insertion of extras with the required room. -/
def CommonTurn : Prop :=
  ∀ (y : ℤ), 1 ≤ y → ∀ (u : ℝ),
    (∀ A B : List Letter, together y u A B →
      ∃ C z D, A = C ++ z::D ∧ turns y u C z (D ++ B)) ∧
    (∀ (A : List Letter) (z : Letter) (B C : List Letter) (w : Letter) (D : List Letter),
      A ++ z::B = C ++ w::D → turns y u A z B →
      turns y u C w D → A = C ∧ z = w ∧ B = D) ∧
    ∀ (A : List Letter) (z : Letter) (B : List Letter), turns y u A z B →
      ∀ b : ℝ,
      let H := (A ++ z::B).foldr readRow (fun j => u*(j:ℝ))
      let x := H 0
      let r := H y - u*y + b
      let k := (ordinaryRun y (b-u*y) (A ++ [z])).cut
      x ≤ r → r < x+1 →
      z.2 = true ∧ z.1 - 2 ≤ k ∧ k+1 ≤ z.1 + 2 ∧
      ∀ w v : List Launch, keepOrdinary w = A → keepOrdinary v = B →
        0 ≤ u → (x = r → u = 0) → room k v →
        let W := w ++ (some z.1,z.2) :: v
        priced y u b (keepOrdinary W) = r ∧
        x + 1 ≤ priced (y+1) u b (lineWord (runPair y u b) W)

namespace Competition

/-- Keep one part of the launches, preserving its internal order. -/
def rows (p : ℤ → Bool) (A : List Letter) : List Letter :=
  A.filter fun z => p z.1

/-- Opposite parts have disjoint radius-one neighbourhoods.
Only sites carrying launches matter. -/
def separatedRows (p : ℤ → Bool) (A : List Letter) : Prop :=
  ∀ z ∈ A, ∀ w ∈ A, p z.1 ≠ p w.1 → z.1+2 < w.1 ∨ w.1+2 < z.1

end Competition

/-- Preserve scores and the identity of the first change under all
interleavings of two separated lists in an arbitrary window. -/
def InterleavedTurn : Prop :=
  ∀ (y : ℤ), 1 ≤ y → ∀ (u : ℝ) (p : ℤ → Bool)
    (P A : List Letter) (z : Letter) (B Q : List Letter),
    p z.1 = true → separatedRows p (A ++ z::B) →
    let D := rows (fun i => !(p i)) (A ++ B)
    (∀ h, (A ++ z::B).foldr readRow h =
      (rows p A ++ z::(rows p B ++ D)).foldr readRow h) ∧
    (turns y u (P ++ A) z (B ++ Q) ↔
      turns y u (P ++ rows p A) z (rows p B ++ D ++ Q))

namespace Competition

/-- The route from output y ends at j and earns the optimum including
the linear initial value. Ties are unrestricted. -/
def winsFrom (n : Counts) (B : Bits) (t : Time) (y : ℤ) (u : ℝ) (j : ℤ) : Prop :=
  ∃ p ∈ routes n (marks B) 0 t y, p.2.1 = j ∧
    offer (initialLine u) p = flow realStep n (marks B) 0 (initialLine u) t y

/-- The book's event at slope zero, extended to linear initial profiles. -/
def sameInput (n : Counts) (B : Bits) (t : Time) (y : ℤ) (u : ℝ) :=
  ∃ j, winsFrom n B t 0 u j ∧ winsFrom n B t y u j

def hasChange (y : ℤ) (u : ℝ) (W : List Letter) : Prop :=
  ∃ A z B, W = A ++ z::B ∧ turns y u A z B

end Competition

/-- Selected meetings suffice. Every common maximizing initial site
is detected by the ordinary finite searches in all large boxes, and
no spurious meeting survives. No restriction to selected optimizers. -/
def SharedInput.{v} : Prop :=
  (∀ n : Counts, good n → ∀ (t : Time) (y : ℤ), 1 ≤ y →
    (∀ (B R : Bits) (u : ℝ) (r : Time), r ≤ t →
      ancestor u r t ((n,B),R) 0 = ancestor u r t ((n,B),R) y →
      sameInput n B t y u) ∧
    ∀ᶠ q : ℕ in atTop, ∀ (B : Bits) (u : ℝ),
      let W := keepOrdinary (supplied (-q : ℤ) (2*q+2) n B t)
      let H := W.foldr readRow (initialLine u)
      H 0 = flow realStep n (marks B) 0 (initialLine u) t 0 ∧
      H y = flow realStep n (marks B) 0 (initialLine u) t y ∧
      (∀ j, sharedAt (applyPair (start y 0) W) (initialLine u) (H 0) (H y) j ↔
        winsFrom n B t 0 u j ∧ winsFrom n B t y u j) ∧
      (sameInput n B t y u ↔ hasChange y u W)) ∧
  ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
    MarkedClocks α P N B → ∀ (t : Time) (y : ℤ), 1 ≤ y → ∀ u : ℝ,
    NullMeasurableSet {ω | sameInput (N ω) (B ω) t y u} P

/-- Identify a unique launch from a meeting or a common initial site,
with the same occurrence under interleaving. The gain requires room
for the two extras. No probability estimate for this condition. -/
def ChangeDetection.{v} : Prop := CommonTurn ∧ InterleavedTurn ∧ SharedInput.{v}

end TetrominoDeposition.Cell
