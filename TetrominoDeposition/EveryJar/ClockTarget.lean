/-
Le Chen. The clock law in L:jar-gap, statements only: the launches are reassigned by one
threshold for each mark, an extra clock takes the vacant place, and the new launches have the
law of the old ones. Finite boxes and finite words. Book, Chapter 13 (the construction, the clock
part of L:jar-gap, its proof). Labels, ranks and boxes follow `Cell.FiniteReassignmentTarget`, which
is the one-cell case with one cut.
-/
module

public import TetrominoDeposition.EveryJar.CutTarget
public import TetrominoDeposition.Cell.FiniteReassignmentTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.EveryJar

open Graphical Landing

/-! ### The ordinary search -/

/-- The sites that accept an offer of the letter (a,g). -/
def jarTakers (g : Mark) (P : JarBoard) (a : ℤ) : Finset ℤ := by
  classical exact ((readers g).image fun c => a + c).filter fun y => JarAccepts g P a y

/-- The cut after the letter (a,g). If the letter is given to the left then the accepting
sites after the cut join the left, and if it is given to the right then the accepting sites
through the cut join the right. -/
def jarNextCut (g : Mark) (P : JarBoard) (k a : ℤ) : ℤ :=
  if a < jarThreshold g P k then
    (insert k (jarTakers g P a)).max' (Finset.insert_nonempty _ _)
  else (insert k ((jarTakers g P a).image fun y => y - 1)).min' (Finset.insert_nonempty _ _)

/-- `jarNextCut` is the cut of L:jar-cut. -/
def JarNextCut : Prop :=
  ∀ (g : Mark) (P : JarBoard) (k a y : ℤ), JarLeftAfter g P k a y ↔ y ≤ jarNextCut g P k a

/-- The ordinary scores and their cut. -/
abbrev JarState := JarBoard × ℤ

/-- A launch before reassignment. The site `none` is that of the extra clock. -/
abbrev JarLaunch := Option ℤ × Mark

/-- A launch at a site. -/
abbrev JarLetter := ℤ × Mark

/-- The ordinary search reads one launch, backwards in time. It ignores the extra clock. -/
def jarRead (s : JarState) (z : JarLaunch) : JarState :=
  match z.1 with
  | none => s
  | some a => (jarSpread z.2 s.1 a, jarNextCut z.2 s.1 s.2 a)

/-- The reassignment: (a,g) goes to a + 1{a ≥ r_g} and (extra,g) to r_g. -/
def jarAssign (r : ℤ) : Option ℤ → ℤ
  | none => r
  | some a => a + if r ≤ a then 1 else 0

/-- The reassigned word on the line. The thresholds are those just before each launch. -/
def jarLineWord : JarState → List JarLaunch → List JarLetter
  | _, [] => []
  | s, z :: w => (jarAssign (jarThreshold z.2 s.1 s.2) z.1, z.2) :: jarLineWord (jarRead s z) w

/-! ### The reassignment in a box -/

/-- The same in the box of sites d, ..., d + L - 1. Only the extra launch is clipped. -/
def jarBoxAssign (d : ℤ) (L : ℕ) (r : ℤ) : Option ℤ → ℤ
  | none => max d (min r (d + L - 1))
  | some a => jarAssign r (some a)

/-- The reassigned word in the box. -/
def jarBoxWord (d : ℤ) (L : ℕ) : JarState → List JarLaunch → List JarLetter
  | _, [] => []
  | s, z :: w =>
    (jarBoxAssign d L (jarThreshold z.2 s.1 s.2) z.1, z.2) :: jarBoxWord d L (jarRead s z) w

/-- At every launch of the word the threshold of its mark is in the box. -/
def JarInside (d : ℤ) (L : ℕ) (s : JarState) (w : List JarLaunch) : Prop :=
  ∀ u z v, w = u ++ z :: v →
    let p := u.foldl jarRead s
    d ≤ jarThreshold z.2 p.1 p.2 ∧ jarThreshold z.2 p.1 p.2 < d + L

/-- A label is a site of the box, counted from its left end, and a mark. -/
abbrev JarLabel (L : ℕ) := ZMod L × Mark

/-- A uniform site and an independent mark of law μ. -/
def jarLabelLaw (L : ℕ) [NeZero L] (μ : Measure Mark) : Measure (JarLabel L) :=
  (uniformOn (univ : Set (ZMod L))).prod μ

/-- The launch of a label at its own site. -/
def jarLocate (d : ℤ) {L : ℕ} (z : JarLabel L) : JarLetter := (d + z.1.val, z.2)

/-- The launch of a label before reassignment: the last site of the box is the extra clock. -/
def jarDecode (d : ℤ) {L : ℕ} (z : JarLabel L) : JarLaunch :=
  (if z.1.val + 1 < L then some (d + z.1.val) else none, z.2)

/-- **The reassignment of finite words.** In a box that contains the thresholds the clipped
word is the word of the line. For each start and each number m of launches, one permutation of
the words of labels carries it out. It keeps every mark, and it preserves the product law for
every law μ of the marks. -/
def JarReassignment : Prop :=
  ∀ (L : ℕ) [NeZero L] (d : ℤ) (s : JarState),
    (∀ w, JarInside d L s w → jarBoxWord d L s w = jarLineWord s w) ∧
    ∀ m : ℕ, ∃ π : Equiv.Perm (Fin m → JarLabel L),
      (∀ x : Fin m → JarLabel L,
        (List.ofFn (π x)).map (jarLocate d) = jarBoxWord d L s ((List.ofFn x).map (jarDecode d)) ∧
          ∀ i, (π x i).2 = (x i).2) ∧
      ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
        MeasurePreserving π (Measure.pi fun _ : Fin m => jarLabelLaw L μ)
          (Measure.pi fun _ : Fin m => jarLabelLaw L μ)

/-! ### The words of the clocks -/

/-- The labels of the launches in forward time, on the sites 0, ..., L - 1: the kth anchor and
the mark of its next unused launch. -/
def jarStream {L : ℕ} (A : ℕ → ZMod L) (B : Marks) (k : ℕ) : JarLabel L :=
  (A k, B (Cell.Competition.keyAt A k))

/-- The clocks and the marks seen from d. -/
def jarShiftMarks (d : ℤ) (B : Marks) : Marks := fun z => B (z.1 + d, z.2)

/-- The number of launches in the box up to time t. -/
def jarCount (d : ℤ) (L : ℕ) [NeZero L] (n : Counts) (t : Time) : ℕ :=
  Ring.total (Ring.sites L (shift d n)) t

/-- The labels of the launches in the box, in forward time. -/
def jarLabels (d : ℤ) (L : ℕ) [NeZero L] (n : Counts) (B : Marks) : ℕ → JarLabel L :=
  jarStream (Ring.anchor (Ring.sites L (shift d n))) (jarShiftMarks d B)

/-- The labels up to time t, latest launch first. -/
def jarSegment (d : ℤ) (L : ℕ) [NeZero L] (n : Counts) (B : Marks) (t : Time) :
    List (JarLabel L) :=
  ((List.range (jarCount d L n t)).map (jarLabels d L n B)).reverse

/-- w lists the launches of the clocks at the sites a, ..., b - 1 during (0,t], latest first. -/
def JarReads (a b : ℤ) (n : Counts) (B : Marks) (t : Time) (w : List JarLetter) : Prop :=
  ∃ J, Cell.Competition.schedule n (Finset.Ico a b) 0 t J ∧ (J.map fun z => (z.1, B z)) = w

/-- The launches that are not at the extra clock. -/
def jarOrdinary (w : List JarLaunch) : List JarLetter :=
  w.filterMap fun z => z.1.map fun a => (a, z.2)

/-- **The finite word law.** On regular clocks the segment lists the launches of the box, and
without its extra clock it lists those of the box less the last site. The number of launches is
Poisson of mean L t, the labels are independent of it, and they are independent with the law of
`jarLabelLaw`. -/
def JarWordLaw.{v} : Prop :=
  ∀ (d : ℤ) (L : ℕ) [NeZero L],
    (∀ n : Counts, regular n → ∀ (B : Marks) (t : Time),
      JarReads d (d + L) n B t ((jarSegment d L n B t).map (jarLocate d)) ∧
      JarReads d (d + L - 1) n B t (jarOrdinary ((jarSegment d L n B t).map (jarDecode d)))) ∧
    ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (Ω : Type v) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Marks),
      Inputs μ P N B →
      let K := fun ω => jarCount d L (N ω)
      let X := fun ω => jarLabels d L (N ω) (B ω)
      Measurable K ∧ Ring.IID P (jarLabelLaw L μ) X ∧ IndepFun K X P ∧
      ∀ t : Time, HasLaw (fun ω => K ω t) (poissonMeasure (L * t)) P ∧
        ∀ (m : ℕ) (D : Set (Fin m → JarLabel L)),
          P {ω | K ω t = m ∧ (fun j : Fin m => X ω j) ∈ D} =
            poissonMeasure (L * t) {m} * (Measure.pi fun _ : Fin m => jarLabelLaw L μ) D

/-- **L:jar-gap, the clock law in a box.** From every start of the ordinary search, the
reassigned word of the box has the law of the word of the clocks of the box, its random length
included. -/
def JarPairedWords.{v} : Prop :=
  ∀ (d : ℤ) (L : ℕ) [NeZero L] (t : Time) (s : JarState) (μ : Measure Mark)
    [IsProbabilityMeasure μ] (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
    ∀ F : List JarLetter → ℝ,
      IdentDistrib
        (fun ω => F (jarBoxWord d L s ((jarSegment d L (N ω) (B ω) t).map (jarDecode d))))
        (fun ω => F ((jarSegment d L (N ω) (B ω) t).map (jarLocate d))) P P

end TetrominoDeposition.EveryJar
