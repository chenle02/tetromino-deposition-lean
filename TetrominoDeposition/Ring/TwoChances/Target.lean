/-
Le Chen. Two chances to exceed a level (row 4, unit 4F): for one fixed set of exterior
launches, duplication against splitting of the two arcs. Book, Chapter 17 (proof of
L:rc-gain).
-/
module

public import TetrominoDeposition.Ring.Exterior.Target
public import TetrominoDeposition.Ring.SplittingTarget
public import TetrominoDeposition.Ring.Lift.Channels

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior

namespace TwoChances

/-- The sites of C_{2L} in either arc, the set A of L:rc-split. -/
def arcs (L : ℕ) : Set (ZMod (2*L)) := {i | ((i.val : ℕ) : ℤ) ∉ exterior L}

open scoped Classical in
/-- The fixed exterior letters through time T, duplicated where flagged. -/
def outer {L : ℕ} (D : List (Background (2*L))) (T : Time) : List (Letter (2*L)) :=
  (D.filter fun d => decide (d.1 ≤ T)).flatMap fixedGroup

open scoped Classical in
/-- The paired word through time T with the exterior launches through T. -/
def paired {L : ℕ} [NeZero L] (D : List (Background (2*L))) (T : Time)
    (n : Counts) (b : Cell.Bits) (u : JarRows (2*L)) : List (Letter (2*L)) :=
  pairedWord (arcs L) T (D.filter fun d => decide (d.1 ≤ T)) n b u

/-- Channel bits and jar rows of the line record: e = false duplicates the
arcs (θ = 0), e = true splits them (θ = 1), as in `Lift.endpoint_inputs`. -/
def bitsOf (e : Bool) : Cell.Bits := fun _ => e

/-- Every full path of the word, with any start and terminal lift, scores at most h. -/
def allBelow {L : ℕ} (u : List (Letter (2*L))) (h : ℝ) : Prop :=
  ∀ (x y q : ℤ) (V : Set ℤ), traceRing u x y q V → (q : ℝ) ≤ h

/-- Every full path that misses the arc I₁ scores at most h. -/
def missBelow {L : ℕ} (u : List (Letter (2*L))) (h : ℝ) : Prop :=
  ∀ (x y q : ℤ) (V : Set ℤ), traceRing u x y q V → Disjoint V (arc L 1) → (q : ℝ) ≤ h

end TwoChances

open TwoChances

/-- 4F · TwoChances. Line inputs of L:rc-box and L:rc-join at D = 1 on a
line record with sticky fraction α; the arcs are duplicated (θ = 0) or split
(θ = 1) from that record, with marks of law `cellLaw α`. Fix exterior
launches D on (0,r] (`fixedOutside (arcs L) r D`, one-cell letters, all
duplicated, none at time 0). Assume
(a) the two 4E bounds, with rate 1/(4B), allowance E and return cost F, for
every chronological completion with the exterior letters of D, and
L/(12B) ≥ 4P + 4F + E; (b) under duplication, probability at least p that
every full path scores at most v r − Δ. Let Φ(s) be the probability under
splitting that every path missing I₁ scores at most v r + s. Then for
prices in [−P,0] and −Δ ≤ s ≤ 0, E:rc-two holds, and E:rc-levels:
Φ(−Δ) ≥ p, and Φ(−Δ/2) ≤ 1/4 once U·B(r)² ≤ ⌊L/16⌋ and U·B(r) < Δ/2. -/
def TwoChancesBound.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ Cj pj : ℝ, 0 < Cj → 0 < pj →
    ∃ U S : ℝ, 1 ≤ U ∧ t₀ ≤ S ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (K : Ω → Cell.Bits), MarkedClocks α P N K →
        let v := Cell.velocity P N (Cell.marks ∘ K) 0
        Box.fullPenalty P N K v B t₀ A c → Box.fullJoin P N K v B 1 Cj pj →
        ∀ (L : ℕ) [NeZero L], 6 ≤ L → ∀ (r : Time), S ≤ (r : ℝ) →
        ∀ D : List (Background (2*L)), fixedOutside (arcs L) r D →
          (∀ d ∈ D, isCell d.2.1.2) → (∀ d ∈ D, d.2.2 = true) → (∀ d ∈ D, 0 < d.1) →
        ∀ (b Pr E F Δ p : ℝ), 0 < b → 0 ≤ Pr → 0 ≤ E → 0 ≤ F → 0 < Δ →
          (L : ℝ) / (12 * b) ≥ 4 * Pr + 4 * F + E →
          (∀ w : Time → List (Letter (2*L)), Chronological r w →
            (∀ T : Time, T ≤ r → part L (w T) = outer D T) → Bounds L b E F v r w) →
          let word := fun (e : Bool) (ω : Ω) =>
            paired D r (N ω) (bitsOf e) (rowsFor (2*L) e (K ω))
          p ≤ P.real {ω | allBelow (word false ω) (v * r - Δ)} →
          let Φ := fun s : ℝ => P.real {ω | missBelow (word true ω) (v * r + s)}
          (∀ (f g : Surface (2*L)), (∀ z, f z ∈ Icc (-Pr) 0) → (∀ z, g z ∈ Icc (-Pr) 0) →
            ∀ s : ℝ, -Δ ≤ s → s ≤ 0 →
              Φ s - Φ (s + 2 * Pr) ^ 2 ≤
                P.real {ω | ¬ wins none f g (v * r + s) (word false ω)} -
                P.real {ω | ¬ wins none f g (v * r + s) (word true ω)}) ∧
          p ≤ Φ (-Δ) ∧
          (U * (B (r : ℝ)) ^ 2 ≤ ((L / 16 : ℕ) : ℝ) → U * B (r : ℝ) < Δ / 2 → Φ (-(Δ / 2)) ≤ 1 / 4)

end TetrominoDeposition.Ring
