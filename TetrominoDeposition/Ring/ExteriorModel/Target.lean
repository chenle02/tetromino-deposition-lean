/-
Le Chen. The exterior model (row 4, unit 4D2): the duplicated ring of 4D, read as fixed
exterior launches and interior proposals of L:rc-split. Book, Chapter 17 (proof of L:rc-gain).
-/
module

public import TetrominoDeposition.Ring.Exterior.Target
public import TetrominoDeposition.Ring.TwoChances.Target

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring

open Graphical Confined Lift Crossing Exterior TwoChances

namespace ExteriorModel

open scoped Classical in
/-- The record whose exterior lines come from the first argument. -/
def mergeCounts (L : ℕ) (n' n : Counts) : Counts :=
  fun i => if i ∈ exterior L then n' i else n i

open scoped Classical in
/-- The bits whose exterior lines come from the first argument. -/
def mergeBits (L : ℕ) (k' k : Cell.Bits) : Cell.Bits :=
  fun p => if p.1 ∈ exterior L then k' p else k p

/-- The time of the ring that produces letter j of the C_L word. -/
def jump (L : ℕ) [NeZero L] (n : Counts) (j : ℕ) : Time :=
  sInf {t | j < total (sites L n) t}

open scoped Classical in
/-- The exterior launches through time r of the duplicated word: each
exterior letter of the C_L word, at its ring time, as a duplicated group. -/
def launches (L : ℕ) [NeZero L] (r : Time) (n : Counts) (k : Cell.Bits) :
    List (Background (2*L)) :=
  ((List.range (total (sites L n) r)).filter fun j =>
      decide ((((letter L n k j).1.val : ℕ) : ℤ) ∈ exterior L)).map fun j =>
    (jump L n j, (lower (letter L n k j).1, (letter L n k j).2), true)

end ExteriorModel

open ExteriorModel

/-- 4D2 · ExteriorModel. (1) For a line record with sticky fraction α, the
exterior launches D are all duplicated, and fixed outside the arcs and
one-cell with positive times almost surely. On two
independent copies, the record with exterior lines from the first copy is
regular with field `merge L (X ω') (X ω)`, its exterior letters are those
of D ω', and its duplicated word is the paired word of D ω' with the
interior of the second copy at θ = 0; win events of this word are null-measurable
on the product and have the probabilities of the duplicated word of one record.
(2) Under the inputs of 4D, with its b, r and p_G, a measurable set of
exteriors of mass at least p_G/2 gives D satisfying hypotheses (a) and
(b) of 4F with E = MmB, F = K₀mB, p = p_G/2 and Δ = δmB. -/
def ExteriorModelBound.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (K : Ω → Cell.Bits), MarkedClocks α P N K →
      let X := fun ω => Cell.fieldOf (N ω) (K ω)
      ∀ (L : ℕ) [NeZero L], 6 ≤ L → ∀ r : Time,
        let D := fun ω => launches L r (N ω) (K ω)
        let pw := fun (e : Bool) (q : Ω × Ω) =>
          paired (D q.1) r (N q.2) (bitsOf e) (rowsFor (2*L) e (K q.2))
        (∀ ω, ∀ d ∈ D ω, d.2.2 = true) ∧
        (∀ᵐ ω ∂P, fixedOutside (arcs L) r (D ω) ∧ (∀ d ∈ D ω, isCell d.2.1.2) ∧
          ∀ d ∈ D ω, 0 < d.1) ∧
        (∀ᵐ q ∂(P.prod P),
          let n' := mergeCounts L (N q.1) (N q.2)
          let k' := mergeBits L (K q.1) (K q.2)
          regular n' ∧ Cell.fieldOf n' k' = merge L (X q.1) (X q.2) ∧
          (∀ T : Time, T ≤ r → part L (doubled (word L n' k' T)) = outer (D q.1) T) ∧
          doubled (word L n' k' r) = pw false q) ∧
        ∀ (v : Option Visit) (f g : Surface (2*L)) (s : ℝ),
          (∀ e : Bool, NullMeasurableSet {q : Ω × Ω | wins v f g s (pw e q)} (P.prod P)) ∧
          (P.prod P).real {q | wins v f g s (pw false q)} =
            P.real {ω | wins v f g s (doubled (word L (N ω) (K ω) r))}) ∧
    ∀ (B : ℝ → ℝ) (t₀ a R A c : ℝ), Box.firstRatios B t₀ a R → 0 < A → 0 < c →
    ∀ (δ t₁ : ℝ) (p : ℝ → ℝ), 0 < δ → (∀ D, 1 ≤ D → 0 < p D) →
    ∀ Cj pj : ℝ, 0 < Cj → 0 < pj →
    ∃ M K₀ C₀ S : ℝ, 0 ≤ M ∧ 1 ≤ K₀ ∧ 1 ≤ C₀ ∧ t₀ ≤ S ∧ t₁ ≤ S ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (K : Ω → Cell.Bits), MarkedClocks α P N K →
        let v := Cell.velocity P N (Cell.marks ∘ K) 0
        Box.fullPenalty P N K v B t₀ A c → Box.lineShortfall P N K v B δ t₁ p →
        Box.fullJoin P N K v B 1 Cj pj →
        ∀ h : Time, S ≤ (h : ℝ) →
          let b := B (h : ℝ)
          ∀ (L : ℕ) [NeZero L], 6 ≤ L → C₀ * b^2 ≤ (L : ℝ) → ∀ m : ℕ, 1 ≤ m →
            let r : Time := (m : Time) * h
            let pG := Real.exp (-(C₀ * m * L / b^2))
            let D := fun ω => launches L r (N ω) (K ω)
            ∃ Good : Set Ω, MeasurableSet Good ∧ pG / 2 ≤ P.real Good ∧
              ∀ ω' ∈ Good,
                fixedOutside (arcs L) r (D ω') ∧ (∀ d ∈ D ω', isCell d.2.1.2) ∧
                (∀ d ∈ D ω', 0 < d.1) ∧
                (∀ w : Time → List (Letter (2*L)), Chronological r w →
                  (∀ T : Time, T ≤ r → part L (w T) = outer (D ω') T) →
                  Bounds L b (M * m * b) (K₀ * m * b) v r w) ∧
                pG / 2 ≤ P.real {ω | allBelow
                  (paired (D ω') r (N ω) (bitsOf false) (rowsFor (2*L) false (K ω)))
                  (v * r - δ * m * b)}

end TetrominoDeposition.Ring
