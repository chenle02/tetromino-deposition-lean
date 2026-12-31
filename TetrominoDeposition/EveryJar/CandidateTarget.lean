/-
Le Chen. T:line-variance (c), statement only. Candidate launches at rate two, with marks
of any joint law, split into the ordinary history and an independent history of proposals.
Every mask gives a good history, and one search bounds the paths of all masks. Book, Chapter 13
(S:jar-more, L:jar-law, Step 3).
-/
module

public import TetrominoDeposition.Cell.ProposalTarget
public import TetrominoDeposition.Cell.DepthTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention

abbrev JarHistory := Counts × Marks

/-- The marks of the candidates assigned to stream e, renumbered at each anchor. -/
def jarCompress (K : Bits) (e : Bool) (b : Marks) : Marks :=
  fun z => b (z.1, originalSlot K e z.1 z.2)

/-- Keep the candidates whose bit is e, with their marks. -/
def jarMasked (X : JarHistory) (K : Bits) (e : Bool) : JarHistory :=
  (portion e X.1 K, jarCompress K e X.2)

/-- The kept history, the rejected one, and the extra bits of the rejected candidates. -/
def jarProposal (X : JarHistory) (x : TrialField) : (JarHistory × JarHistory) × Bits :=
  let K := keepMask x
  ((jarMasked X K true, jarMasked X K false), compress K false (extraMask x))

/-- For every mask, also one chosen by the process, both histories are good. A mark g fires in a
stream exactly when it fires among the candidates and its bit selects the stream. -/
def JarSplit : Prop :=
  ∀ n : Counts, good n → ∀ (b : Marks) (K : Bits) (e : Bool),
    good (portion e n K) ∧
    ∀ (i : ℤ) (t : Time) (g : Mark),
      fires (portion e n K) (jarCompress K e b) i t g ↔
        fires (candidates n) b i t g ∧ K (i, leftLim (candidates n i) t) = e

/-- The masked history is a measurable function of the history and the mask together. Hence it is
measurable for every measurable random mask, with no independence. -/
def JarMaskReaders : Prop :=
  ∀ e : Bool, Measurable fun p : JarHistory × Bits => jarMasked p.1 p.2 e

/-- Independent marks of any joint law, split by a fixed mask with infinitely many bits of both
kinds at every anchor. The fair mask is almost surely of this form. -/
def JarMarkLaw : Prop :=
  (∀ᵐ K ∂coinLaw unitInterval.half, richMask K) ∧
  ∀ K, richMask K → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    let M := Measure.infinitePi fun _ : ℤ × ℕ => μ
    MeasurePreserving (fun b => (jarCompress K true b, jarCompress K false b)) M (M.prod M)

/-- With independent fair keep bits, the kept and the rejected histories are independent and each
has the law of the given history. The extra bits of the rejected candidates are independent of
both histories and of each other. -/
def JarProposalLaw.{u} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (δ : unitInterval)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
    let X := fun ω => (N ω, B ω)
    let ρ := P.map X
    MeasurePreserving (fun p : Ω × TrialField => jarProposal (X p.1) p.2)
      (P.prod (fieldLaw δ)) ((ρ.prod ρ).prod (coinLaw δ))

/-- One search among the candidates bounds the search in every masked history. Its depth has the
bounds of rate two. On one event, for all masks, marks and subwindows of (s,t], it bounds the
number of steps, the displacement and the score of every path from the fixed end. -/
def JarSearches.{u} : Prop :=
  (∀ n : Counts, good n → ∀ (K : Bits) (e : Bool) (side : EndFixed) (J C : Finset ℤ)
    (s t : Time) (z : ℤ) (k : ℕ),
    seek side (portion e n K) J C s t z k → seek side (candidates n) J C s t z k) ∧
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    (∀ (side : EndFixed) (J C : Finset ℤ) (s t : Time), s ≤ t → ∀ z : ℤ,
      DepthLaw P (fun ω => seek side (candidates (N ω)) J C s t z)
        (J.card * C.card * (2 * ((t : ℝ) - s)))) ∧
    ∀ᵐ ω ∂P, ∀ (side : EndFixed) (s t : Time), s ≤ t → ∀ z : ℤ,
      let D := extent (seek side (candidates (N ω)) outputs inputs s t z)
      ∀ (K : Bits) (e : Bool) (b : Marks) (r v : Time), s ≤ r → v ≤ t →
        ∀ w : Set Time, w ⊆ Ioc r v → ∀ (x y : ℤ) (cs : List ℤ) (q : ℤ), side.pin x y = z →
          Route (portion e (N ω) K) b r y w cs x q →
            cs.length ≤ D ∧ |x - y| ≤ 4 * (D : ℤ) ∧ |q| ≤ 4 * (D : ℤ)

/-- C2 of T:line-variance (c) for every joint jar law. -/
def JarCandidates.{u} : Prop :=
  JarSplit ∧ JarMaskReaders ∧ JarMarkLaw ∧ JarProposalLaw.{u} ∧ JarSearches.{u}

end TetrominoDeposition.EveryJar
