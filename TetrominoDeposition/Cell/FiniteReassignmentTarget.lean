/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WordDualityTarget
public import TetrominoDeposition.Ring.Uniform

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

abbrev Label (L : ℕ) := ZMod L × Bool

variable {L : ℕ} [NeZero L]

def labelLaw (L : ℕ) [NeZero L] (α : unitInterval) : Measure (Label L) :=
  (uniformOn (univ : Set (ZMod L))).prod (bernoulliMeasure true false α)

/-- Rank k uses the next unused index at the selected site. -/
def keyAt (A : ℕ → ZMod L) (k : ℕ) : Key :=
  ((A k).val, ((Finset.range k).filter fun j => A j = A k).card)

def labelStream (A : ℕ → ZMod L) (B : Bits) (k : ℕ) : Label L :=
  (A k, B (keyAt A k))

def blockSites (L : ℕ) [NeZero L] : Finset ℤ :=
  Finset.univ.image (fun i : ZMod L => (i.val : ℤ))

def asLetter (z : Label L) : Letter := (z.1.val,z.2)

def word (n : ℕ) (X : ℕ → Label L) : List Letter :=
  ((List.range n).map fun k => asLetter (X k)).reverse

end Competition

open Competition

/-- The actual clock slots in a finite line interval. The product law
is for the entire forward stream of sites and their original marks.
Reading a fixed count backwards gives the word for the search. -/
def LineWordLaw.{v} : Prop :=
  ∀ (L : ℕ) [NeZero L],
    (∀ (n : Counts), regular n → ∀ t : Time,
      let C := Ring.sites L n
      let J := ((List.range (Ring.total C t)).map (keyAt (Ring.anchor C))).reverse
      Competition.schedule n (blockSites L) 0 t J ∧
        ∀ B : Bits, Competition.letters B J = word (Ring.total C t) (labelStream (Ring.anchor C) B)) ∧
    ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
      MarkedClocks α P N B →
      let K := fun ω => Ring.total (Ring.sites L (N ω))
      let X := fun ω => labelStream (Ring.anchor (Ring.sites L (N ω))) (B ω)
      Measurable K ∧ Ring.IID P (labelLaw L α) X ∧ IndepFun K X P ∧
      ∀ t : Time, HasLaw (fun ω => K ω t) (poissonMeasure (L*t)) P ∧
        ∀ (m : ℕ) (D : Set (Fin m → Label L)),
          P {ω | K ω t = m ∧ (fun j : Fin m => X ω j.val) ∈ D} =
            poissonMeasure (L*t) {m} * (Measure.pi fun _ : Fin m => labelLaw L α) D

namespace Competition

variable {L : ℕ} [NeZero L]

/-- Physical site of a label on the enlarged interval starting at d. -/
def locateLabel (d : ℤ) (z : Label L) : Letter := (d + z.1.val,z.2)

/-- Before reassignment, reserve the last index as the extra clock. -/
def decode (d : ℤ) (z : Label L) : Launch :=
  (if z.1.val+1 < L then some (d+z.1.val) else none,z.2)

/-- Only the extra site is clipped to the enlarged interval.
The ordinary labels keep the line rule, even at an exit. -/
def boxAssign (d : ℤ) (L : ℕ) (k : ℤ) : Option ℤ → ℤ
  | none => max d (min (k+1) (d+L-1))
  | some i => imageSite k i

def boxSend (d : ℤ) (L : ℕ) (p : Race) (z : Launch) : Race :=
  match z.1 with
  | none => ⟨p.original,act p.enlarged (boxAssign d L p.cut none) z.2,p.cut⟩
  | some _ => send p z

/-- Read in increasing backward age. Use the cut before this launch. -/
def moved (d : ℤ) (L : ℕ) : Race → List Launch → List Letter
  | _, [] => []
  | p, z::zs => (boxAssign d L p.cut z.1,z.2) :: moved d L (boxSend d L p z) zs

def lineWord : Race → List Launch → List Letter
  | _, [] => []
  | p, z::zs => (assign p.cut z.1,z.2) :: lineWord (send p z) zs

/-- Test the ordinary cut just before each launch, including extras. -/
def inside (d : ℤ) (L : ℕ) (p : Race) (w : List Launch) : Prop :=
  ∀ u z v, w = u ++ (z :: v) →
    let j := (u.foldl send p).cut + 1
    d ≤ j ∧ j < d+L

end Competition

/-- At each length a single permutation of words preserves the product
law at every parameter. Whenever the line vacancy is inside the box,
the site assignment is exactly the line assignment. -/
def Reassignment : Prop :=
  ∀ (L : ℕ) [NeZero L] (d : ℤ),
    (∀ k : ℤ, d ≤ k+1 → k+1 < d+L → boxAssign d L k = assign k) ∧
    (∀ p w, inside d L p w → Competition.moved d L p w = lineWord p w) ∧
    ∀ (p : Race) (m : ℕ), ∃ σ : Equiv.Perm (Fin m → Label L),
      (∀ (x : Fin m → Label L),
        (List.ofFn (σ x)).map (locateLabel d) = Competition.moved d L p ((List.ofFn x).map (decode d)) ∧
          ∀ i, (σ x i).2 = (x i).2) ∧
      ∀ α : unitInterval, MeasurePreserving σ (Measure.pi fun _ : Fin m => labelLaw L α)
        (Measure.pi fun _ : Fin m => labelLaw L α)

namespace Competition

def keepOrdinary (w : List Launch) : List Letter :=
  w.filterMap fun z => z.1.map fun i => (i,z.2)

variable (d : ℤ) (L : ℕ) [NeZero L]

/-- The label stream up to time t in increasing backward age. -/
def segment (n : Counts) (B : Bits) (t : Time) : List (Label L) :=
  let C := Ring.sites L (shift d n)
  let X := labelStream (Ring.anchor C) (fun z => B (z.1+d,z.2))
  ((List.range (Ring.total C t)).map X).reverse

/-- Give the rightmost clock the role of the extra clock. -/
def supplied (n : Counts) (B : Bits) (t : Time) : List Launch :=
  (segment d L n B t).map (decode d)

def raw (n : Counts) (B : Bits) (t : Time) : List Letter :=
  (segment d L n B t).map (locateLabel d)

/-- The letters read a complete time-ordered list of clock slots. -/
def readsOn (a b : ℤ) (n : Counts) (B : Bits) (t : Time) (w : List Letter) : Prop :=
  ∃ J, schedule n (Finset.Ico a b) 0 t J ∧ letters B J = w

end Competition

/-- Finite implementation of the comparison on actual clocks. After
moving the vacancy, the full word has the law of the original word
on the enlarged interval. This includes its random length. -/
def PairedWords.{v} : Prop :=
  ∀ (d : ℤ) (L : ℕ) [NeZero L] (t : Time),
    (∀ (n : Counts), regular n → ∀ B : Bits,
      readsOn d (d+L) n B t (raw d L n B t) ∧
      readsOn d (d+L-1) n B t (keepOrdinary (supplied d L n B t))) ∧
    ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
      MarkedClocks α P N B → ∀ p : Race,
        ∀ F : List Letter → ℝ,
          IdentDistrib (fun ω => F (Competition.moved d L p (supplied d L (N ω) (B ω) t)))
            (fun ω => F (raw d L (N ω) (B ω) t)) P P

end TetrominoDeposition.Cell
