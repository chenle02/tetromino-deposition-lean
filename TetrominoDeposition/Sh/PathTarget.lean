/-
Le Chen. T:sh-order, U2. Physical columns and paths with a move reward. Book, Chapter 20.
Statement only.
-/
module

public import TetrominoDeposition.Cell.CellTiltTarget
public import TetrominoDeposition.Graphical.Reader

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

universe u

/-- The physical statements use columns, including for the square. -/
def Piece (g : Mark) : Prop := g = (10, false) ∨ g = (1, true)

def PhysicalInputs : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts), Clocks P N → ∀ g : Mark, Piece g →
    Inputs (Measure.dirac g) P N (fun _ _ => g)

/-- The affine score and the actual flat column share physical units. -/
def PhysicalScores : Prop :=
  ∀ n : Counts, good n → ∀ g : Mark, Piece g → ∀ (t : Time) (i : ℤ),
    (∀ u : ℝ, flow realStep n (fun _ => g) 0 (fun x => u * x) t i - u * i =
      lineScore n (fun _ => g) i (initialWindow t) .output u) ∧
    ((flow raise n (fun _ => g) 0 0 t i : ℕ) : ℝ) =
      lineScore n (fun _ => g) i (initialWindow t) .output 0

/-- Only the reward changes. The predecessor offsets, the last-launch rule
and the stay count carried by Graphical.Route are unchanged. -/
def reward (ρ : ℝ) (cs : List ℤ) : ℝ :=
  (cs.count 0 : ℝ) + ρ * ((cs.length : ℝ) - cs.count 0)

def moves (ρ : ℝ) (n : Counts) (b : Bits) (s : Time) (y : ℤ) (w : Set Time)
    (cs : List ℤ) (x : ℤ) (v : ℝ) : Prop :=
  (∃ q, Route n (marks b) s y w cs x q) ∧ v = reward ρ cs

/-- Physical input x, physical output y. A missing endpoint has value ⊥. -/
def valuesAt (ρ : ℝ) (n : Counts) (b : Bits) (s t : Time) (x y : ℤ) : Set ℝ :=
  {v | ∃ cs, moves ρ n b s y (Ioc s t) cs x v}

def best (ρ : ℝ) (n : Counts) (b : Bits) (s t : Time) (x y : ℤ) : WithBot ℝ := by
  classical
  let V := valuesAt ρ n b s t x y
  exact if V.Nonempty then ↑(sSup V) else ⊥

/-- Both directions keep the tilt u times input minus output. -/
def offers (ρ : ℝ) (n : Counts) (b : Bits) (z : ℤ) (w : Window)
    (side : EndFixed) (u : ℝ) : Set ℝ :=
  {v | ∃ (i : ℤ) (a : ℝ),
    best ρ n b w.val.1 w.val.2 (side.start z i) (side.finish z i) = ↑a ∧
      v = a + u * ((side.start z i : ℝ) - side.finish z i)}

def score (ρ : ℝ) (n : Counts) (b : Bits) (z : ℤ) (w : Window)
    (side : EndFixed) (u : ℝ) : ℝ :=
  sSup (offers ρ n b z w side u)

/-- For a single-cell mark the nonzero offsets read from neighbours. -/
def step (ρ : ℝ) : Rule ℝ := fun g j h =>
  realStep g j (fun c => h c + if c = j then 0 else ρ)

def run (ρ : ℝ) (n : Counts) (b : Bits) (s : Time) (h : Profile ℝ) :=
  flow (step ρ) n (marks b) s h

def WordLaw : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1,
    (∀ (e : Bool) (h : Profile ℝ), step ρ (cell e) 0 h =
      if e then max (h 0 + 1) (max (h (-1) + ρ) (h 1 + ρ)) else h 0 + 1) ∧
    ∀ n b s y w cs x v, moves ρ n b s y w cs x v →
      x = y + cs.sum ∧ |x-y| ≤ (cs.length : ℤ) ∧
      ρ * (cs.length : ℝ) ≤ v ∧ v ≤ cs.length

/-- A launch at the cut r belongs to the earlier interval. Words list
the later part first. The maximum ranges over all intermediate sites. -/
def CutLaw : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ n : Counts, good n → ∀ (b : Bits) (s r t : Time),
    s ≤ r → r ≤ t → ∀ x y : ℤ,
    (∀ cs v, moves ρ n b s y (Ioc s t) cs x v ↔
      ∃ z later earlier a d, moves ρ n b r y (Ioc r t) later z d ∧
        moves ρ n b s z (Ioc s r) earlier x a ∧ cs = later ++ earlier ∧ v = a + d) ∧
    IsGreatest (range fun z => best ρ n b s r x z + best ρ n b r t z y)
      (best ρ n b s t x y)

def PathMaxima : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, Causal (flow (step ρ)) ∧
    ∀ n : Counts, good n → ∀ b : Bits,
    Evolves (step ρ) (flow (step ρ)) n (marks b) ∧
    ∀ s t : Time, s ≤ t → ∀ y : ℤ,
      {x | best ρ n b s t x y ≠ ⊥}.Finite ∧ (0 : WithBot ℝ) ≤ best ρ n b s t y y ∧
      (∀ x, (best ρ n b s t x y = ⊥ ↔ valuesAt ρ n b s t x y = ∅) ∧
        (∀ v : ℝ, best ρ n b s t x y = ↑v ↔ IsGreatest (valuesAt ρ n b s t x y) v) ∧
        best ρ n b s s x y = if x = y then 0 else ⊥) ∧
      ∀ h : Profile ℝ, IsGreatest
        {a | ∃ x v cs, moves ρ n b s y (Ioc s t) cs x v ∧ a = h x + v}
        (run ρ n b s h t y)

/-- The incoming identity needs only good clocks. For the two directions
together we use the existing simultaneous search event. -/
def ScoreMaxima : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ n : Counts, good n → ∀ (b : Bits) (z : ℤ)
    (w : Window) (u : ℝ),
    run ρ n b w.val.1 (fun x => u * x) w.val.2 z - u * z = score ρ n b z w .output u ∧
    (exactDepth n → ∀ side : EndFixed,
      let D := extent (seek side n {0} {-1,0,1} w.val.1 w.val.2 z)
      IsGreatest (offers ρ n b z w side u) (score ρ n b z w side u) ∧
      0 ≤ score ρ n b z w side u ∧ score ρ n b z w side u ≤ (1 + |u|) * D ∧
      ∀ v : ℝ, |score ρ n b z w side u - score ρ n b z w side v| ≤ D * |u-v|)

/-- At zero move reward, recover the original integer paths and passages
and the original real score in both directions for arbitrary bits. -/
def CellRecovery : Prop :=
  step 0 = realStep ∧
  (∀ n b s y w cs x (q : ℤ), moves 0 n b s y w cs x q ↔ Route n (marks b) s y w cs x q) ∧
  ∀ n : Counts, good n → ∀ b : Bits,
    (∀ s t : Time, s ≤ t → ∀ x y : ℤ,
      best 0 n b s t x y = (passage n (marks b) s t x y).map (fun a : ℤ => (a : ℝ))) ∧
    ∀ z w side u, score 0 n b z w side u = lineScore n (marks b) z w side u

def full : Bits := fun _ => true

def xi (ρ : ℝ) (n : Counts) (t : Time) (u : ℝ) (i : ℤ) : ℝ :=
  run ρ n full 0 (fun x => u * x) t i

/-- For arbitrary initial anchors the physical profile is twice their
adjacent maximum. The tilted profile has a constant initial shift. -/
def SquareConversion : Prop :=
  ∀ n : Counts, good n →
    (∀ (s : Time) (h : Profile ℝ) (t : Time), s ≤ t → ∀ i : ℤ,
      let a := run 1 n full s h t
      flow realStep n (fun _ => (10, false)) s (fun j => 2 * max (h (j-1)) (h j)) t i =
        2 * max (a (i-1)) (a i)) ∧
    ∀ (t : Time) (u : ℝ) (i : ℤ),
      2 * max (xi 1 n t u (i-1)) (xi 1 n t u i) =
        flow realStep n (fun _ => (10, false)) 0 (fun x => 2*u*x) t i + 2 * max (-u) 0 ∧
      lineScore n (fun _ => (10, false)) i (initialWindow t) .output (2*u) =
        2 * (max (score 1 n full (i-1) (initialWindow t) .output u - u)
          (score 1 n full i (initialWindow t) .output u) - max (-u) 0)

/-- A bar path in physical cells has the same offsets and four times
the normalized reward. Its two directional scores use physical tilt 4u. -/
def BarConversion : Prop :=
  (∀ n s y w cs x (q : ℤ),
    Route n (fun _ => (1, true)) s y w cs x q ↔
      moves (3/4) n full s y w cs x ((q : ℝ) / 4)) ∧
  ∀ n : Counts, good n →
    (∀ (s : Time) (h : Profile ℝ) (t : Time), s ≤ t → ∀ i : ℤ,
      flow realStep n (fun _ => (1, true)) s (fun j => 4 * h j) t i =
        4 * run (3/4) n full s h t i) ∧
    (∀ (s t : Time), s ≤ t → ∀ x y : ℤ,
      best (3/4) n full s t x y =
        (passage n (fun _ => (1, true)) s t x y).map (fun a : ℤ => (a : ℝ) / 4)) ∧
    (∀ (t : Time) (u : ℝ) (i : ℤ), xi (3/4) n t u i =
      flow realStep n (fun _ => (1, true)) 0 (fun x => 4*u*x) t i / 4) ∧
    (exactDepth n → ∀ z w side u, score (3/4) n full z w side u =
      lineScore n (fun _ => (1, true)) z w side (4*u) / 4)

/-- The final conversion uses the actual flat integer columns. -/
def FlatColumns : Prop :=
  ∀ n : Counts, good n → ∀ (t : Time) (i : ℤ),
    ((flow raise n (fun _ => (10, false)) 0 0 t i : ℕ) : ℝ) =
      2 * max (xi 1 n t 0 (i-1)) (xi 1 n t 0 i) ∧
    ((flow raise n (fun _ => (1, true)) 0 0 t i : ℕ) : ℝ) = 4 * xi (3/4) n t 0 i

def PathLayer : Prop :=
  PhysicalInputs.{u} ∧ PhysicalScores ∧ WordLaw ∧ CutLaw ∧ PathMaxima ∧ ScoreMaxima ∧
  CellRecovery ∧ SquareConversion ∧ BarConversion ∧ FlatColumns

end TetrominoDeposition.Sh
