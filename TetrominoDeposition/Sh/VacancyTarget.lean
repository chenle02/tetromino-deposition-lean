/-
Le Chen. T:sh-order, X1a. The square vacancy at one cut. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorPathsTarget
public import TetrominoDeposition.Exchange.PriceSampleDefs

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor

namespace Vacancy

abbrev Scores := ℤ → WithBot ℝ

/-- Two unpriced arrival arrays and the common free continuation. -/
structure Rows where
  A : Scores
  B : Scores
  H : Scores

def rows (n : Counts) (T : Time) (A B : Sources) (c : Layer) : Rows :=
  ⟨arrival n A (pre T) c, arrival n B (pre T) c, continuation n c (post 0)⟩

/-- The prefix includes a ring at positive backward age s. -/
def face (T s : Time) : Layer := if s = 0 then pre T else post (T - s)

def left (A : Sources) : Sources := { A with site := fun i => A.site i - 1 }

def maximum (n : Counts) (T : Time) (A : Sources) : ℝ :=
  sSup (totals n A (pre T) (post 0))

def delta (n : Counts) (T : Time) (A B : Sources) : ℝ :=
  maximum n T A - maximum n T B

def live (F : Scores) := {i | F i ≠ ⊥}

def value (F H : Scores) : WithBot ℝ := sSup (range fun i => F i + H i)

/-- The update and its transpose specialize Bar.launchArr and Bar.contArr
to rewards (1,1), in anchor units. -/
def launch (j : ℤ) (F : Scores) (i : ℤ) : WithBot ℝ :=
  if i = j then F j + (↑(1 : ℝ) : WithBot ℝ)
  else if i = j-1 ∨ i = j+1 then max (F i) (F j + (↑(1 : ℝ) : WithBot ℝ)) else F i

def backward (j : ℤ) (H : Scores) (i : ℤ) : WithBot ℝ :=
  if i = j then
    max (H j + (↑(1 : ℝ) : WithBot ℝ))
      (max (H (j-1) + (↑(1 : ℝ) : WithBot ℝ)) (H (j+1) + (↑(1 : ℝ) : WithBot ℝ)))
  else H i

def update (D : Rows) (j : ℤ) : Rows := ⟨launch j D.A, launch j D.B, D.H⟩

def combined (D : Rows) (b : ℝ) (i : ℤ) : WithBot ℝ :=
  max (D.A i) (D.B i + ↑b)

/-- Left wins ties at reached sites. Empty sites have no label. -/
def label (D : Rows) (b : ℝ) (i : ℤ) : Option Bool :=
  if combined D b i = ⊥ then none
  else if D.A i < D.B i + ↑b then some false else some true

def hat (D : Rows) (b : ℝ) : Scores :=
  Exchange.PriceSample.shiftArr (combined D b) (label D b)

def dest (D : Rows) (b : ℝ) (j : ℤ) : ℤ :=
  if label D b j = some true then j-1 else j

def tie (D : Rows) (b : ℝ) : Prop :=
  ∃ i, D.A i ≠ ⊥ ∧ D.A i = D.B i + ↑b

def exceptions (D : Rows) : Set ℝ :=
  {b | tie D b ∨ ∃ j, tie (update D j) b}

def boundary (D : Rows) (b : ℝ) (z : ℤ) : Prop :=
  D.B z + ↑b < D.A z ∧ D.A (z+1) < D.B (z+1) + ↑b

def base (D : Rows) (b : ℝ) : ℝ :=
  WithBot.unbotD 0 (value (hat D b) D.H)

/-- B_j. Update both classes, recompute their winning labels, then shift. -/
def first (D : Rows) (b : ℝ) (j : ℤ) : ℝ := base (update D j) b

/-- A ring in the suffix, after the shift. The site is already translated. -/
def last (D : Rows) (b : ℝ) (i : ℤ) : ℝ :=
  WithBot.unbotD 0 (value (hat D b) (backward i D.H))

/-- The two terms in the negative age derivative, each relative to the base. -/
def generator (D : Rows) (b : ℝ) : ℝ :=
  (∑' i, (last D b i - base D b)) - ∑' j, (first D b j - base D b)

structure Missing where
  site : ℤ
  score : ℝ

/-- The two rows of E:sh-vacancy-2. -/
def missingLeft (z : ℤ) (u w : ℝ) : Missing :=
  ⟨if u + 1 > w then z+1 else z, min (u+1) w⟩

def missingRight (z : ℤ) (u w : ℝ) : Missing :=
  ⟨if w + 1 > u then z-1 else z, min u (w+1)⟩

def restore (F : Scores) (m : Missing) (i : ℤ) : WithBot ℝ :=
  max (F i) (if i = m.site then ↑m.score else ⊥)

def excess (D : Rows) (b : ℝ) (j : ℤ) (m : Missing) : ℝ :=
  max (m.score + WithBot.unbotD 0 (D.H m.site) - first D b j) 0

def gain (D : Rows) (z : ℤ) (b : ℝ) : ℝ :=
  if boundary D b z then
    let u := WithBot.unbotD 0 (D.A z)
    let w := WithBot.unbotD 0 (D.B (z+1)) + b
    excess D b z (missingLeft z u w) + excess D b (z+1) (missingRight z u w)
  else 0

def price (D : Rows) (z : ℤ) : ℝ := ∫ b : ℝ, gain D z b

/-- X at a cut in increasing backward age. -/
def weight (n : Counts) (T : Time) (A B : Sources) (s : Time) (z : ℤ) : ℝ :=
  price (rows n T A B (face T s)) z

/-- Inserting one ring into an empty instant changes the prefix at the
post layer and the suffix at the pre layer. -/
def OneRing : Prop :=
  ∀ n m : Counts, good n → good m → ∀ (T t : Time), t ≤ T → ∀ j : ℤ,
    (∀ i, ¬ring n i t) →
    (∀ i u, ring m i u ↔ ring n i u ∨ (i = j ∧ u = t)) →
    ∀ A B : Sources,
      let D := rows n T A B (pre t)
      rows n T A B (post t) = D ∧
      rows m T A B (post t) = update D j ∧
      rows m T A B (pre t) = { D with H := backward j D.H }

/-- Finite arrivals, ordered labels and a finite exceptional set common
to all one-ring tests at this cut. -/
def Regular (D : Rows) : Prop :=
  (live D.A).Finite ∧ (live D.B).Finite ∧
  (∀ i, D.H i ≠ ⊥) ∧ (exceptions D).Finite ∧
  ∀ b : ℝ,
    (∀ i j, label D b i = some true → label D b j = some false → i < j) ∧
    InjOn (dest D b) (live (combined D b)) ∧
    dest D b '' live (combined D b) = live (hat D b) ∧
    value (hat D b) D.H = ↑(base D b) ∧
    ∀ j, value (hat (update D j) b) D.H = ↑(first D b j) ∧
      value (hat D b) (backward j D.H) = value (launch j (hat D b)) D.H ∧
      value (hat D b) (backward j D.H) = ↑(last D b j)

/-- Matched arrays agree away from a boundary. For each of the two
launches at a boundary, restoring one entry gives the shift-first array. -/
def Paired (D : Rows) (b : ℝ) : Prop :=
  (∀ j ∈ live (combined D b), ¬boundary D b j → ¬boundary D b (j-1) →
    launch (dest D b j) (hat D b) = hat (update D j) b) ∧
  ∀ z, boundary D b z → ∀ u w : ℝ, D.A z = ↑u → D.B (z+1) + ↑b = ↑w →
    let L := missingLeft z u w
    let R := missingRight z u w
    hat (update D z) b L.site = ⊥ ∧ hat (update D (z+1)) b R.site = ⊥ ∧
    launch (z-1) (hat D b) = restore (hat (update D z) b) L ∧
    launch (z+1) (hat D b) = restore (hat (update D (z+1)) b) R ∧
    last D b (z-1) - first D b z = excess D b z L ∧
    last D b (z+1) - first D b (z+1) = excess D b (z+1) R

/-- One finite support for all prices. Pair the two sums off the finite
exceptional set, then integrate in price at this fixed cut. -/
def Balance (D : Rows) : Prop :=
  (∃ S : Finset ℤ, ∀ b : ℝ, ∀ j ∉ S,
    last D b j = base D b ∧ first D b j = base D b ∧ gain D j b = 0) ∧
  (∀ b ∉ exceptions D, Paired D b ∧ generator D b = ∑' z, gain D z b) ∧
  (∀ z, Integrable (gain D z) ∧ 0 ≤ price D z) ∧
  Integrable (generator D) ∧ (∫ b : ℝ, generator D b) = ∑' z, price D z

/-- X1a on actual cuts, including the two endpoint scores. -/
def AtCuts : Prop :=
  ∀ n : Counts, good n → ∀ T : Time, 0 < T → ∀ A B : Sources, Separated A B →
    (∀ c, IsLayer none c → c ∈ Icc (pre T) (post 0) →
      let D := rows n T A B c
      value D.A D.H = ↑(maximum n T A) ∧ value D.B D.H = ↑(maximum n T B) ∧
      Regular D ∧ Balance D) ∧
    ∀ b : ℝ,
      base (rows n T A B (face T 0)) b = max (maximum n T (left A)) (maximum n T B + b) ∧
      base (rows n T A B (face T T)) b = max (maximum n T A) (maximum n T B + b)

end Vacancy

def AnchorVacancy : Prop := Vacancy.OneRing ∧ Vacancy.AtCuts

end TetrominoDeposition.Sh
