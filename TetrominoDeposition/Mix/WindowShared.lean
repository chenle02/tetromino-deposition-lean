/-
Le Chen. The statements shared by the proofs of `WindowPay` and `PaySum`: where a crossing
starts, the exchange of box letters with outer letters, and the law of the inner word.
Definitions only, no proofs. Book, Chapter 14 (L:power-log).
-/
module

public import TetrominoDeposition.Mix.PaySumTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

/-- `start_cut`: only a sticky launch next to the cut starts a crossing. -/
def StartCut : Prop := ∀ (p : Race) (h : Profile ℝ) (x r : ℝ) (i : ℤ) (e : Bool),
  Optimal p (readRow (i,e) h) x r → ¬ crossed p (readRow (i,e) h) x →
  crossed (send p (some i,e)) h x →
  e = true ∧ ((p.cut = i ∧ (send p (some i,e)).cut+1 = i+1) ∨
    (p.cut = i-1 ∧ (send p (some i,e)).cut+1 = i-1))

/-- `first_unique`: a word has at most one first crossing. -/
def FirstUnique : Prop := ∀ (y : ℤ) (u b : ℝ) (A D A' D' : List Launch) (i i' : ℤ), 1 ≤ y →
  A ++ (some i,true) :: D = A' ++ (some i',true) :: D' →
  FirstAt y u b A i D → FirstAt y u b A' i' D' → A = A' ∧ i = i' ∧ D = D'

/-- The letters outside the box (m,m+K] and not at the vacancy. -/
def outerPart (m : ℤ) (K : ℕ) (V : List Launch) : List Launch :=
  V.filter fun z => (boxCode m K z).isNone

/-- One letter is inside and the other outside, or both are stays. -/
def FreePair (m : ℤ) (K : ℕ) (a b : Launch) : Prop :=
  (boxCode m K a).isSome ≠ (boxCode m K b).isSome ∨ (a.2 = false ∧ b.2 = false)

/-- V' is V after the exchange of two free neighbours. -/
def FreeSwap (m : ℤ) (K : ℕ) (V V' : List Launch) : Prop :=
  ∃ A a b D, FreePair m K a b ∧ V = A ++ a :: b :: D ∧ V' = A ++ b :: a :: D

/-- `core_swap`: a free exchange keeps the original boards and the cut, for every race. -/
def CoreSwap : Prop := ∀ (m : ℤ) (K : ℕ) (a b : Launch), FreePair m K a b →
  Quiet m [a,b] → Quiet (m+K) [a,b] → ∀ p : Race,
    (send (send p a) b).original = (send (send p b) a).original ∧
      (send (send p a) b).cut = (send (send p b) a).cut

/-- `mix_swap`: free exchanges link windows with one outer word and one inner shape. -/
def MixSwap : Prop := ∀ (m : ℤ) (K : ℕ) (V V' : List Launch),
  outerPart m K V = outerPart m K V' → shape (boxPart m K V) = shape (boxPart m K V') →
  Relation.ReflTransGen (FreeSwap m K) V V'

/-- `cross_swap`: a free exchange keeps the heights, the first crossing and its site. If the
crossing launch is inside, then the shape of the inner letters after it is the same too. -/
def CrossSwap : Prop := ∀ (m : ℤ) (K : ℕ) (V V' : List Launch), FreeSwap m K V V' →
  Quiet m V → Quiet (m+K) V → ∀ (y : ℤ) (u b : ℝ) (U R : List Launch), 1 ≤ y → 0 ≤ u →
    (∀ j, suffixHeight u (U ++ V' ++ R) j = suffixHeight u (U ++ V ++ R) j) ∧
    ∀ A i, CrossesIn y u b U V R A i → ∃ A', CrossesIn y u b U V' R A' i ∧
      crossSite y u b (U ++ A') i = crossSite y u b (U ++ A) i ∧
      ((boxCode m K (some i,true)).isSome → shape (boxPart m K A') = shape (boxPart m K A))

/-- `box_atom`: with the other words and the outer letters fixed, the inner word has the law of
a window with K+1 labels, up to one factor. -/
def BoxAtom : Prop := ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
  ∀ (d : ℤ) (H : ℕ) [NeZero H] (s t T : Time), s ≤ t → t ≤ T →
  ∀ (m : ℤ) (K : ℕ), d ≤ m+1 → m+K+1 < d+H → ∀ U R O : List Launch,
    let X := fun s t ω => sliceWord d H (N ω) (B ω) s t
    ∃ c : ℝ, 0 ≤ c ∧ ∀ W : List (Label (K+1)),
      P.real {ω | X t T ω = U ∧ X 0 s ω = R ∧ outerPart m K (X s t ω) = O ∧
        boxPart m K (X s t ω) = W} = c * wordMass α (t-s) W

end TetrominoDeposition.Mix
