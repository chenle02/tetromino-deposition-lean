/-
Graphical construction on the integer line. Book, Chapter 1 (catalogue), Chapter 2
(L:graphical). The count and stopped-input conventions agree with the single-cell
statement.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Graphical

abbrev Time := ℝ≥0
abbrev Counts := ℤ → Time → ℕ
abbrev Shape := Fin 20
/-- False means supported, true means edge-first. -/
abbrev Mark := Shape × Bool
abbrev Marks := ℤ × ℕ → Mark
abbrev Column := Finset ℕ
abbrev Profile (A : Type) := ℤ → A
abbrev Flow (A : Type) := Counts → Marks → Time → Profile A → Time → Profile A

/-- Cells (horizontal offset, vertical offset), in the order of Figure F:catalogue. -/
def piece (p : Shape) : Finset (ℤ × ℕ) :=
  match p.val with
  | 0  => {(0,0),(1,0),(2,0),(3,0)}
  | 1  => {(0,0),(0,1),(0,2),(0,3)}
  | 2  => {(0,0),(0,1),(1,1),(2,1)}
  | 3  => {(0,1),(1,1),(2,0),(2,1)}
  | 4  => {(0,0),(0,1),(0,2),(1,2)}
  | 5  => {(0,2),(1,0),(1,1),(1,2)}
  | 6  => {(0,0),(0,1),(1,0),(2,0)}
  | 7  => {(0,0),(0,1),(0,2),(1,0)}
  | 8  => {(0,0),(1,0),(1,1),(1,2)}
  | 9  => {(0,0),(1,0),(2,0),(2,1)}
  | 10 => {(0,0),(0,1),(1,0),(1,1)}
  | 11 => {(0,1),(1,0),(1,1),(2,0)}
  | 12 => {(0,1),(0,2),(1,0),(1,1)}
  | 13 => {(0,0),(1,0),(1,1),(2,1)}
  | 14 => {(0,0),(0,1),(1,1),(1,2)}
  | 15 => {(0,1),(1,0),(1,1),(2,1)}
  | 16 => {(0,0),(0,1),(0,2),(1,1)}
  | 17 => {(0,0),(1,0),(1,1),(2,0)}
  | 18 => {(0,1),(1,0),(1,1),(1,2)}
  | _  => {(0,0)}

def rows (g : Mark) (j : ℤ) : Column :=
  ((piece g.1).filter fun z => z.1 = j).image Prod.snd

def footprint (g : Mark) := (piece g.1).image Prod.fst

/-- The minimum cost is minus the largest finite contact offset.
Support tests all rows (only the bottom can minimize). Edge tests use exposed sides. -/
def costs (g : Mark) (c : ℤ) : Finset ℕ :=
  rows g c ∪ if g.2 then
    ((piece g.1).filter fun z => |z.1 - c| = 1 ∧ (c, z.2) ∉ piece g.1).image
      fun z => z.2 + 1
    else ∅

def readers (g : Mark) := (Finset.Icc (-1 : ℤ) 4).filter fun c => (costs g c).Nonempty

def cost (g : Mark) (c : ℤ) :=
  if h : (costs g c).Nonempty then (costs g c).min' h else 0

def weight (g : Mark) (j c : ℤ) : ℤ :=
  1 + ((rows g j).sup id : ℕ) - (cost g c : ℤ)

/-- Heights here are indexed relative to the anchor. The floor is at row zero. -/
def landing (g : Mark) (h : Profile ℕ) := (readers g).sup fun c => h c - cost g c

def raise (g : Mark) (j : ℤ) (h : Profile ℕ) := landing g h + 1 + (rows g j).sup id

def top (v : Column) := v.sup fun r => r + 1

def deposit (g : Mark) (j : ℤ) (v : Profile Column) :=
  v j ∪ (rows g j).image fun r => landing g (top ∘ v) + r

def StepBounds : Prop :=
  ∀ g, ∀ j ∈ footprint g, j ∈ readers g ∧ 1 ≤ weight g j j ∧
    ∀ c ∈ readers g, |c - j| ≤ 4 ∧ -1 ≤ weight g j c ∧ weight g j c ≤ 4

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Count records at different anchors are independent. -/
def Clocks (P : Measure Ω) (N : Ω → Counts) : Prop :=
  Measurable N ∧
  (∀ᵐ ω ∂P, ∀ a, N ω a 0 = 0 ∧ Monotone (N ω a) ∧ IsCadlag (N ω a)) ∧
  iIndepFun (fun a ω => N ω a) P ∧
  (∀ a, HasIndepIncrements (fun t ω => N ω a t) P) ∧
  ∀ a, ∀ s t : Time, s ≤ t →
    HasLaw (fun ω => N ω a t - N ω a s) (poissonMeasure (t - s)) P

def Inputs (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) : Prop :=
  Clocks P N ∧ Measurable B ∧ IndepFun N B P ∧ iIndepFun (fun i ω => B ω i) P ∧
  ∀ i, HasLaw (fun ω => B ω i) μ P

def Realizable.{u} (μ : Measure Mark) : Prop :=
  ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S), IsProbabilityMeasure P ∧
    ∃ (N : S → Counts) (B : S → Marks), Inputs μ P N B

def ring (n : Counts) (a : ℤ) (t : Time) :=
  0 < t ∧ leftLim (n a) t < n a t

def fires (n : Counts) (b : Marks) (a : ℤ) (t : Time) (g : Mark) :=
  ring n a t ∧ b (a, leftLim (n a) t) = g

def regular (n : Counts) : Prop :=
  ∀ a, n a 0 = 0 ∧ Monotone (n a) ∧ IsCadlag (n a) ∧
    (∀ T, {t | t ≤ T ∧ ring n a t}.Finite) ∧
    ∀ t, ring n a t → n a t = leftLim (n a) t + 1 ∧
      ∀ a', a' ≠ a → n a' t = leftLim (n a') t

/-- A chain of exactly k steps. It may skip rings and ignore marks.
The initial window is (s,t], with every subsequent right end excluded. -/
def chain (n : Counts) (s : Time) : ℕ → ℤ → Set Time → Prop
  | 0, _, _ => True
  | k+1, x, w => ∃ u ∈ w, ∃ j ∈ Finset.Icc (0 : ℤ) 3, ring n (x-j) u ∧
      ∃ c ∈ Finset.Icc (-1 : ℤ) 4, chain n s k (x-j+c) (Ioo s u)

def DepthBound (P : Measure Ω) (N : Ω → Counts) : Prop :=
  ∀ s t : Time, s ≤ t → ∀ x : ℤ, ∀ k : ℕ, 1 ≤ k →
    let E := {ω | chain (N ω) s k x (Ioc s t)}
    NullMeasurableSet E P ∧ P.real E ≤ (24 * ((t : ℝ) - s)) ^ k / k.factorial

def good (n : Counts) : Prop :=
  regular n ∧ ∀ s t : Time, s ≤ t → ∀ x : ℤ, ∃ k, ¬chain n s (k+1) x (Ioc s t)

def cover (n : Counts) (b : Marks) (x : ℤ) (t : Time) :=
  ∃ a g, fires n b a t g ∧ x-a ∈ footprint g

/-- A route records the predecessor offsets in reverse time, the starting
column and the total signed weight. A stay still consumes the latest launch. -/
inductive Route (n : Counts) (b : Marks) (s : Time) :
    ℤ → Set Time → List ℤ → ℤ → ℤ → Prop
  | stop {x w} (none : ∀ u ∈ w, ¬cover n b x u) : Route n b s x w [] x 0
  | step {x w u a g c rest y z} (hu : u ∈ w) (fire : fires n b a u g)
      (hit : x-a ∈ footprint g) (last : ∀ v ∈ w, cover n b x v → v ≤ u)
      (read : c ∈ readers g) (tail : Route n b s (a+c) (Ioo s u) rest y z) :
      Route n b s x w (c :: rest) y (weight g (x-a) c + z)

def routes (n : Counts) (b : Marks) (s t : Time) (x : ℤ) : Set (List ℤ × ℤ × ℤ) :=
  {p | Route n b s x (Ioc s t) p.1 p.2.1 p.2.2}

def PathFormula (U : Flow ℕ) (n : Counts) (b : Marks) : Prop :=
  ∀ s t : Time, s ≤ t → ∀ x, (routes n b s t x).Finite ∧
    (∀ h, IsGreatest ((fun p => (h p.2.1 : ℤ) + p.2.2) '' routes n b s t x)
      (U n b s h t x : ℤ)) ∧
    ∀ k, ¬chain n s (k+1) x (Ioc s t) → U n b s 0 t x ≤ 4 * k

/-- The path is extended constantly through its starting time.
At a covering launch the whole row reads the pre-launch state. -/
def Solution {A : Type} [TopologicalSpace A] (update : Mark → ℤ → Profile A → A)
    (n : Counts) (b : Marks) (s : Time) (h : Profile A) (H : Time → Profile A) : Prop :=
  (∀ t, t ≤ s → H t = h) ∧
  (∀ x, IsCadlag (fun t => H t x)) ∧
  (∀ x r t, s ≤ r → r ≤ t → (∀ u ∈ Ioc r t, ¬cover n b x u) → H r x = H t x) ∧
  ∀ u, s < u → ∀ a g, fires n b a u g → ∀ j ∈ footprint g,
    H u (a+j) = update g j (fun c => leftLim (fun t => H t (a+c)) u)

/-- Counts include t. Unrevealed marks are padded with a fixed symbol. -/
def stopped (n : Counts) (b : Marks) (t : Time) : Counts × Marks :=
  (fun i r => n i (min r t), fun p => if p.2 < n p.1 t then b p else (19, false))

def Causal {A : Type} [MeasurableSpace A] (U : Flow A) : Prop :=
  ∀ s t x, ∃ read : (Counts × Marks) × Profile A → A, Measurable read ∧
    ∀ n b h, U n b s h t x = read (stopped n b t, h)

def shift {A : Type} (d : ℤ) (v : Profile A) : Profile A := fun x => v (x+d)
def shiftMarks (d : ℤ) (b : Marks) : Marks := fun p => b (p.1+d, p.2)

/-- Local data compare actual marked points. Earlier counts or unread marks
need not agree. One depth test on the first input controls the whole trajectory. -/
def Locality {A : Type} (U : Flow A) (n : Counts) (b : Marks) : Prop :=
  ∀ s t : Time, s ≤ t → ∀ x k, ¬chain n s k x (Ioc s t) →
  ∀ n' b' h h', good n' →
    (∀ y : ℤ, |y-x| ≤ 4 * (k : ℤ) → h y = h' y) →
    (∀ a : ℤ, |a-x| ≤ 4 * (k : ℤ) → ∀ u ∈ Ioc s t, ∀ g,
      fires n b a u g ↔ fires n' b' a u g) →
    ∀ r ∈ Icc s t, U n b s h r x = U n' b' s h' r x

def Evolves {A : Type} [TopologicalSpace A] (update : Mark → ℤ → Profile A → A)
    (U : Flow A) (n : Counts) (b : Marks) : Prop :=
  (∀ s h, Solution update n b s h (U n b s h) ∧
    ∀ H, Solution update n b s h H → H = U n b s h) ∧
  (∀ r s t, r ≤ s → s ≤ t → ∀ h, U n b r h t = U n b s (U n b r h s) t) ∧
  (∀ d s h t, U (shift d n) (shiftMarks d b) s (shift d h) t = shift d (U n b s h t)) ∧
  Locality U n b

/-- Finite columns carry the discrete topology. -/
abbrev columnTopology : TopologicalSpace Column := ⊥
local instance : TopologicalSpace Column := columnTopology

/-- L:graphical. One pair of measurable readers works for all good clocks,
all marks, all start times and all profiles, including unbounded profiles.
A column is an arbitrary finite set of occupied nonnegative rows. -/
def GraphicalConstruction.{u} : Prop :=
  StepBounds ∧
  (∀ μ : Measure Mark, IsProbabilityMeasure μ → Realizable.{u} μ) ∧
  (∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → Counts), Clocks P N → DepthBound P N ∧ ∀ᵐ ω ∂P, good (N ω)) ∧
  ∃ (U : Flow ℕ) (V : Flow Column), Causal U ∧ Causal V ∧
    ∀ n, good n → ∀ b,
      Evolves raise U n b ∧ PathFormula U n b ∧ Evolves deposit V n b ∧
      ∀ s v t, top ∘ V n b s v t = U n b s (top ∘ v) t

end TetrominoDeposition.Graphical
