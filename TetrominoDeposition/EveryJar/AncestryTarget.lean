/-
Le Chen. T:line-variance (c). The leftmost parent and its descendants. Book, Chapter 13
(S:jar-parent, E:jar-update, E:jar-mass, E:jar-ancestors).
-/
module

public import TetrominoDeposition.Graphical.Reader
public import TetrominoDeposition.Landing.Target
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.EveryJar

open Graphical

/-- The profile h is relative to the anchor. Subtract in the integers so
a negative offer cannot tie a zero offer. -/
def jarScore (g : Mark) (h : Profile ℕ) (c : ℤ) : ℤ :=
  (h c : ℤ) - (cost g c : ℤ)

/-- The fallback is unused, even when the landing height is zero. -/
def jarOffset (g : Mark) (h : Profile ℕ) : ℤ :=
  let W := (readers g).filter fun c => jarScore g h c = (landing g h : ℤ)
  if hW : W.Nonempty then W.min' hW else 0

/-- The parent map on absolute sites uses a single offset per launch. -/
def jarParent (a : ℤ) (g : Mark) (h : Profile ℕ) (y : ℤ) : ℤ :=
  if y - a ∈ footprint g then a + jarOffset g h else y

/-- S:jar-parent and E:jar-update. Every output attains its own update
using the least maximizing input, including ties across the footprint. -/
def JarParentRule : Prop :=
  ∀ (g : Mark) (h : Profile ℕ),
    let c := jarOffset g h
    c ∈ readers g ∧ -1 ≤ c ∧ c ≤ (Landing.width g : ℤ) ∧
    (∀ d ∈ readers g, jarScore g h d ≤ jarScore g h c ∧
      (jarScore g h d = jarScore g h c → c ≤ d)) ∧
    (∀ j ∈ footprint g, (raise g j h : ℤ) = (h c : ℤ) + weight g j c) ∧
    ∀ a : ℤ, Monotone (jarParent a g h)

/-- The two faces at a physical time for the flat start. -/
def jarWindow (closedTop : Bool) (t : Time) : Set Time :=
  if closedTop then Ioc 0 t else Ioo 0 t

def jarValue (n : Counts) (b : Marks) (closedTop : Bool) (t : Time) (y : ℤ) : ℕ :=
  if closedTop then flow raise n b 0 0 t y
  else Function.leftLim (fun s => flow raise n b 0 0 s y) t

/-- Trace the selected inputs backwards. The outer horizon T for the keys
is fixed. A stay uses a key and the next search is strictly earlier. -/
def jarTrace (n : Counts) (b : Marks) (T : Time) :
    ℤ → Set Time → List (Key × ℤ) → ℤ → Prop
  | y, w, [], x => x = y ∧ ∀ p, ¬visible n b T y w p
  | y, w, (p, c) :: tail, x =>
      latest n b T y w p ∧ c ∈ readers (b p) ∧
      c = jarOffset (b p) (shift p.1 (jarValue n b false (stamp n T p))) ∧
      jarTrace n b T (p.1 + c) (Ioo 0 (stamp n T p)) tail x

/-- Total version. On good counts the trace exists and is unique. -/
def jarSelected (n : Counts) (b : Marks) (closedTop : Bool) (t : Time) (y : ℤ) :
    List (Key × ℤ) × ℤ := by
  classical
  exact if h : ∃ p : List (Key × ℤ) × ℤ, jarTrace n b t y (jarWindow closedTop t) p.1 p.2
    then h.choose else ([], y)

def jarAncestor (n : Counts) (b : Marks) (closedTop : Bool) (t : Time) (y : ℤ) : ℤ :=
  (jarSelected n b closedTop t y).2

def jarDescendants (n : Counts) (b : Marks) (closedTop : Bool) (t : Time) : Set ℤ :=
  {y | jarAncestor n b closedTop t y = 0}

/-- The selected list and its origin at zero. Both faces use the same
ordinary history. A launch at the upper time acts only on the closed face. -/
def JarParentPaths : Prop :=
  ∀ n : Counts, good n → ∀ b : Marks,
    (∀ (closedTop : Bool) (y : ℤ), jarSelected n b closedTop 0 y = ([], y)) ∧
    ∀ t : Time,
      (∀ closedTop : Bool,
        let Z := jarAncestor n b closedTop t
        Monotone Z ∧
        (∀ d y : ℤ, jarAncestor (shift d n) (shiftMarks d b) closedTop t y = Z (y+d) - d) ∧
        ∀ y : ℤ,
          let p := jarSelected n b closedTop t y
          let w := jarWindow closedTop t
          let q := (jarValue n b closedTop t y : ℤ)
          (∀ l x, jarTrace n b t y w l x ↔ (l, x) = p) ∧
          Route n b 0 y w (p.1.map Prod.snd) (Z y) q ∧
          ∀ cs x v, Route n b 0 y w cs x v → v ≤ q) ∧
      (∀ y, ¬cover n b y t → jarAncestor n b true t y = jarAncestor n b false t y) ∧
      ∀ a g, fires n b a t g → ∀ y,
        jarAncestor n b true t y =
          jarAncestor n b false t (jarParent a g (shift a (jarValue n b false t)) y)

/-- Joint readers on a bounded horizon. Singleton tests give the discrete
sigma algebra on the countable set of keyed lists and origins. -/
def JarParentReaders : Prop :=
  ∀ (T : Time) (closedTop : Bool),
    ∃ R : (Counts × Marks) × Time × ℤ → List (Key × ℤ) × ℤ,
      (∀ p, MeasurableSet {z | R z = p}) ∧
      ∀ n, good n → ∀ b t, t ≤ T → ∀ y, R ((n,b),t,y) = jarSelected n b closedTop t y

def jarMove (d : ℤ) (X : Counts × Marks) : Counts × Marks :=
  (shift d X.1, shiftMarks d X.2)

/-- The field at site y is U evaluated on the history recentered at y. -/
def jarIncoming (closedTop : Bool) (t : Time) (U : Counts × Marks → ℝ≥0∞)
    (X : Counts × Marks) : ℝ≥0∞ :=
  ∑' y : ℤ, (jarDescendants X.1 X.2 closedTop t).indicator (fun i => U (jarMove i X)) y

/-- One finite enclosing interval over a whole time window, then E:jar-mass
and E:jar-ancestors at each deterministic time. The interval may be empty. -/
def JarDescendantLaw.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ]
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
    let X := fun ω => (N ω, B ω)
    (∀ᵐ ω ∂P, ∀ T : Time, ∃ R : ℕ, ∀ t : Time, t ≤ T → ∀ closedTop : Bool,
      let D := jarDescendants (N ω) (B ω) closedTop t
      D.Finite ∧ OrdConnected D ∧ D ⊆ Icc (-(R : ℤ)) (R : ℤ)) ∧
    ∀ (t : Time) (closedTop : Bool),
      let Z := fun ω => jarAncestor (N ω) (B ω) closedTop t
      let size := fun ω => (jarDescendants (N ω) (B ω) closedTop t).ncard
      AEMeasurable Z P ∧
      (∀ U : Counts × Marks → ℝ≥0∞, Measurable U →
        let total := ∫⁻ ω, jarIncoming closedTop t U (X ω) ∂P
        let received := fun i : ℤ =>
          ∫⁻ ω, {v | Z v i = 0}.indicator (fun v => U (jarMove i (X v))) ω ∂P
        let sent := fun i : ℤ =>
          ∫⁻ ω, {v | Z v 0 = -i}.indicator (fun v => U (X v)) ω ∂P
        AEMeasurable (jarIncoming closedTop t U ∘ X) P ∧
        total = (∑' i, received i) ∧ (∀ i, received i = sent i) ∧
        (∑' i, sent i) = ∫⁻ ω, U (X ω) ∂P) ∧
      Integrable (fun ω => (size ω : ℝ)) P ∧ (∫ ω, (size ω : ℝ) ∂P) = 1 ∧
      ∀ d : ℕ, NullMeasurableSet {ω | Z ω 0 ≠ Z ω d} P ∧
        Integrable (fun ω => ((min (size ω) d : ℕ) : ℝ)) P ∧
        (∫ ω, ((min (size ω) d : ℕ) : ℝ) ∂P) = P.real {ω | Z ω 0 ≠ Z ω d}

/-- C1 of T:line-variance (c) for every joint jar law. -/
def JarAncestry.{u} : Prop :=
  JarParentRule ∧ JarParentPaths ∧ JarParentReaders ∧ JarDescendantLaw.{u}

end TetrominoDeposition.EveryJar
