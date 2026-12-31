/-
Le Chen. T:sh-order, I12e. P:sh-bar-exchange B5, two windows. Book, Chapter 20. Uses the
relative coordinates and six options of Exchange.WindowsDefs. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightPathsTarget
public import TetrominoDeposition.Sh.UprightFamilyTarget
public import TetrominoDeposition.Exchange.WindowsDefs

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

/-- Coordinates are relative to the cut. The horizon can itself be a
launch time. Only the cut must be ring-free. -/
structure Admissible (s : System) : Prop where
  time : 0 < s.cut.1 ∧ s.cut.1 < s.hor
  good : Graphical.good s.counts
  marks : s.bits = full
  ordered : ∀ k, s.list.site k < s.list.j
  quiet : ∀ i, ¬ Graphical.ring s.counts i s.rest.toNNReal
  reads : ∀ (t : ℝ) (i : ℤ) (e : Bool), -s.cut.1 ≤ t → t < s.rest →
    (Launch s.axis t (i,e) ↔ Launch (Bar.edgeAxis s.counts) (t - s.rest) (i + s.cut.2,e))

/-- Both windows are on specified layers. Each can take either face. -/
structure Pair where
  a : Layer
  b : Layer
  first : Set ℤ
  second : Set ℤ
  region : Set (ℝ × ℤ)

def Fits (V : Pair) (s : System) : Prop :=
  IsLayer none V.a ∧ IsLayer none V.b ∧
    before (-s.cut.1) ≤ V.a ∧ time V.a < 0 ∧ 0 < time V.b ∧ V.b ≤ before s.rest

def data (s : System) : CutData :=
  cutData s.counts s.rest.toNNReal s.hor.toNNReal s.list

def best (s : System) (J : Bool) : ℝ :=
  if J then (data s).M else (data s).J

/-- Test the two shifts independently of any price label. Runs reads
the initial offer of the path in its own class, with A encoded by true. -/
def Catches (V : Pair) (s : System) (L : ℝ) : Prop :=
  ∀ o ∈ sixOptions, ∀ (J : Bool) (p : History) (c : ℝ), s.Runs o J p c →
    best s J - 5*L ≤ c + pay p →
      p.site V.a ∈ V.first ∧ p.site V.b ∈ V.second ∧
      ∀ a, IsLayer o a → V.a ≤ a → a ≤ V.b → (time a, p.site a) ∈ V.region

/-- A launch belongs to the intervening piece exactly when the piece
contains its input and output layers. Read at the departure site. -/
def Agree (V : Pair) (s s' : System) : Prop :=
  ∀ (t : ℝ) (i : ℤ) (e : Bool), V.a ≤ before t → after t ≤ V.b → (t,i) ∈ V.region →
    (Launch s.axis t (i,e) ↔ Launch s'.axis t (i,e))

def offer (s : System) (J : Bool) (x : ℤ) (c : ℝ) : Prop :=
  if J then ∃ k, s.list.site k = x + s.cut.2 ∧ c = s.list.offer k
  else x + s.cut.2 = s.list.j ∧ c = 0

/-- Ordinary arrivals include an initial offer. Free continuations do not. -/
def arrivals (s : System) (a : Layer) (J : Bool) (i : ℤ) : Set ℝ :=
  {x | ∃ (p : History) (c : ℝ), p.Across s.axis none (before (-s.cut.1)) a ∧
    offer s J p.start c ∧ p.finish = i ∧ x = c + pay p}

def continuations (s : System) (b : Layer) (i : ℤ) : Set ℝ :=
  {x | ∃ p : History, p.Across s.axis none b (before s.rest) ∧ p.start = i ∧ x = pay p}

/-- Missing entries must match. All finite maxima must be attained. -/
def Offset (X Y : ℤ → Set ℝ) (I : Set ℤ) : Prop :=
  ∃ c : ℝ, ∀ i ∈ I, ∃ r : WithBot ℝ, Best (X i) r ∧ Best (Y i) (r + (c : WithBot ℝ))

def Arrays (V : Pair) (s s' : System) : Prop :=
  (∀ J, Offset (arrivals s V.a J) (arrivals s' V.a J) V.first) ∧
    Offset (continuations s V.b) (continuations s' V.b) V.second

/-- The two concrete fields of uprightFamily on a good sample, at
arbitrary horizon. The cut measure and Y keep their original units. -/
def capped (s : System) (L : ℝ) : ℝ :=
  let n := s.counts
  let r := s.rest.toNNReal
  let H := s.hor.toNNReal
  let l := uprightOffers s.list
  (∫ b in Bar.priceSet Bar.move n Bar.edgeMarks r H l s.cut,
    Bar.cappedInt Bar.stay Bar.move n Bar.edgeMarks r H l s.cut (4*L) b) / 16

def meeting (s : System) : ℝ :=
  Bar.meetCount s.counts s.hor.toNNReal s.hor (uprightOffers s.list) s.cut

/-- Equality in book units and at the normalized sample reader. -/
def Comparison : Prop :=
  ∀ s s' : System, Admissible s → Admissible s' →
    ∀ (L : ℝ) (V : Pair), 0 < L → Fits V s → Fits V s' →
      Catches V s L → Catches V s' L → Agree V s s' → Arrays V s s' →
        (data s').XL s'.cut.2 L = (data s).XL s.cut.2 L ∧
        capped s' L = capped s L ∧ meeting s' = meeting s

end TetrominoDeposition.Sh.Upright.Windows

namespace TetrominoDeposition.Sh

/-- Fixed-cut locality needs only the conversion at a fixed horizon. -/
def UprightWindows.{u} : Prop :=
  UprightPaths.{u} → Upright.PriceUnits → Upright.Windows.Comparison

end TetrominoDeposition.Sh
