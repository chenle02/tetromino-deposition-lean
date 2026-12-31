/-
Le Chen. From the sum in one box to the gain at each price: two statements only. The
old word is marked at the first crossing of the whole word. The new word has its first
crossing at the same launch, so it determines the window and the box, and the sum over windows
and boxes costs nothing. Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.BoxSumTarget
public import TetrominoDeposition.Mix.WindowMove
public import TetrominoDeposition.Mix.LogReduction

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

/-- The word A ++ (i,true) :: R, latest launch first, has its first crossing at the launch i. Here
y is the separation, u the slope and b the price. Stays never start a crossing. -/
def FirstAt (y : ℤ) (u b : ℝ) (A : List Launch) (i : ℤ) (R : List Launch) : Prop :=
  let x := suffixHeight u (A ++ (some i,true) :: R) 0
  let p := A.foldl send (runPair y u b)
  ¬ crossed p (readRow (i,true) (suffixHeight u R)) x ∧
    crossed (send p (some i,true)) (suffixHeight u R) x

/-- The site of the path at the first crossing, just right of the cut. -/
def crossSite (y : ℤ) (u b : ℝ) (A : List Launch) (i : ℤ) : ℤ :=
  (send (A.foldl send (runPair y u b)) (some i,true)).cut + 1

/-- The first crossing of the whole word U ++ V ++ R lies in the window V, at the launch i after
the letters A of V. -/
def CrossesIn (y : ℤ) (u b : ℝ) (U V R A : List Launch) (i : ℤ) : Prop :=
  ∃ D, V = A ++ (some i,true) :: D ∧ FirstAt y u b (U ++ A) i (D ++ R)

/-- The box (m,n] at the site c: the first quiet pairs at a distance of at least l from c on each
side. It depends only on c and on the sticky launches of ordinary sites. -/
def BoxAt (w : List Launch) (l : ℕ) (c m n : ℤ) : Prop :=
  (m + l ≤ c ∧ Quiet m w ∧ ∀ k, m < k → k + l ≤ c → ¬ Quiet k w) ∧
  (c + l ≤ n ∧ Quiet n w ∧ ∀ k, c + l ≤ k → k < n → ¬ Quiet k w)

/-- The label of a launch in the box (m,m+K]. The vacancy has the last label, as in `decode`. -/
def boxCode (m : ℤ) (K : ℕ) (z : Launch) : Option (Label (K+1)) :=
  match z.1 with
  | none => some (((K:ℕ) : ZMod (K+1)),z.2)
  | some j => if m < j ∧ j ≤ m+K then some (((j-m-1).toNat : ZMod (K+1)),z.2) else none

/-- The launches in the box and at the vacancy, in their order. -/
def boxPart (m : ℤ) (K : ℕ) (w : List Launch) : List (Label (K+1)) := w.filterMap (boxCode m K)

/-- The complete layers in all runs with a mean of at least r. -/
def allLayers {ι : Type*} [Fintype ι] (r : ℝ) (σ : Shape ι) : ℝ :=
  longLayers r σ.1 + (σ.2.map fun q => (longLayers r q.2 : ℝ)).sum

/-- **The old event in one window.** The whole word has its first crossing in V and a price gap of
at most g. The box at the crossing lies in the ordinary sites [d,d+H-1) of the supply, has at most
4l labels, and its part of V is regular with at least Y complete layers. -/
def OldIn (d : ℤ) (H l : ℕ) (Λ r Y : ℝ) (y : ℤ) (u b g : ℝ) (U V R : List Launch) : Prop :=
  let W := U ++ V ++ R
  suffixHeight u W y - u*y + b - suffixHeight u W 0 ≤ g ∧
  ∃ (A : List Launch) (i m : ℤ) (K : ℕ), CrossesIn y u b U V R A i ∧
    BoxAt V l (crossSite y u b (U ++ A) i) m (m+K) ∧
    d ≤ m+1 ∧ m+K+1 < d+H ∧ K+1 ≤ 4*l ∧
    RegularShape Λ r (shape (boxPart m K V)) ∧ Y ≤ allLayers r (shape (boxPart m K V))

/-- **The new event in one window.** The first crossing of the whole word is again in V, so events
of different windows are disjoint. The gain at the same price is at least g. -/
def NewIn (y : ℤ) (u b g : ℝ) (U V R : List Launch) : Prop :=
  (∃ A i, CrossesIn y u b U V R A i) ∧ netGain y u b g (U ++ V ++ R)

/-- **One window**, to be derived from `BoxSum`. The lead w pays the old gap g and leaves g. The
conditions are those of `BoxSum` for a box of at most 4l labels. With l at least 2 the crossing site
is not the first site of the box, so a sticky launch at the vacancy stays inside. The words of the
times after the window and before it are arbitrary. -/
def WindowPay : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    ∀ (d : ℤ) (H : ℕ) [NeZero H] (s t T : Time), s ≤ t → t ≤ T →
    ∀ (l w : ℕ) (a Λ r Y g : ℝ), 2 ≤ l → 0 < a → a ≤ 1/8 → 1 ≤ Λ → 0 < g → 2*g ≤ w →
      a*Λ*(4*l)^2 ≤ 1 → a*Λ*(4*l)*r ≤ 1 → C*Real.log (8*l) ≤ r →
      C*Real.log (8*l) ≤ a*Y → C*w^2*Real.log (8*l) ≤ a*Y →
      ∀ (y : ℤ) (u b : ℝ), 1 ≤ y → 0 ≤ u →
        let X := fun s t ω => sliceWord d H (N ω) (B ω) s t
        (α:ℝ)*(a*Y)*P.real {ω | OldIn d H l Λ r Y y u b g (X t T ω) (X s t ω) (X 0 s ω)} ≤
          C*(l:ℝ)^3*P.real {ω | NewIn y u b g (X t T ω) (X s t ω) (X 0 s ω)}

/-- **The gain at each price**, to be derived from `WindowPay`, `RegularWindow`, `QuietEnds` and a
lower bound for the number of letters in a window. The physical age s/α is cut into ⌈s⌉ equal
windows. The box size is l, a is the share of deleted layers, r the length of a long run and g the
width of the price mesh. One constant serves all fractions. -/
def PaySum : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ α : unitInterval, 0 < (α:ℝ) → ∀ (s a r g : ℝ) (l : ℕ),
    1 ≤ s → 0 < a → 1 ≤ g →
    C*Real.log (2+s) ≤ l → C*Real.log ((2+s)*l) ≤ r →
    C*a*(l:ℝ)^2 ≤ 1 → C*a*l*r ≤ 1 → C*α*l*r ≤ 1 →
    C*α*Real.log (2*l) ≤ a → C*α*g^2*Real.log (2*l) ≤ a →
    WidePay.{v} α (lattice α s) g (a*g/(C*(l:ℝ)^3))

end TetrominoDeposition.Mix
