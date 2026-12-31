/-
Le Chen. Local measurability and the law of confined one-cell connections. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Cell.FreshTarget
public import TetrominoDeposition.Ring.Confined.Route
public import TetrominoDeposition.Ring.Confined.Walk

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring

open Graphical Lift

namespace Confined

open scoped Classical in
/-- Both colours at lifts in J, observed only on subintervals of (s,t].
The site map e is the identity on the line and rep L for both ring words. -/
def localData (J : Set ℤ) (s t : Time) (e : ℤ → ℤ) (n : Counts) (b : Cell.Bits) :
    Cell.Observation → ℕ :=
  Cell.region (fun p => if p.1 ∈ J then Ioc s t else ∅)
    (fun p => Cell.fieldOf n b (e p.1, p.2))

/-- All ordered pairs in I must connect in the same realization. Each
path stays inside J and attains the inclusive raw reward threshold h. -/
def joins (I J : Set ℤ) (h : ℝ) (R : ℤ → ℤ → ℤ → Set ℤ → Prop) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∃ (q : ℤ) (V : Set ℤ), V ⊆ J ∧ h ≤ (q : ℝ) ∧ R x y q V

end Confined

open Confined

/-- A single measurable event in the local observations reads all three
connection events on regular records. On an interval injective modulo L
the observations have identical laws, including for duplication at 2L. -/
def ConfinedLaw.{u} : Prop :=
  ∀ (a d i j : ℤ) (h : ℝ) (s t : Time), s ≤ t →
    let I := Icc i j
    let J := Icc a d
    let line := fun n b => joins I J h (traceLine n b s (Ioc s t))
    ∃ E : Set (Cell.Observation → ℕ), MeasurableSet E ∧
      (∀ n b, regular n → (localData J s t id n b ∈ E ↔ line n b)) ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L → InjOn (fun z : ℤ => (z : ZMod L)) J →
        let w := fun m r => (word L m r t).drop (total (sites L m) s)
        let small := fun m r => joins I J h (traceRing (w m r))
        let large := fun m r => joins I J h (traceRing (doubled (w m r)))
        (∀ m r, regular m →
          (localData J s t (rep L) m r ∈ E ↔ small m r) ∧
          (localData J s t (rep L) m r ∈ E ↔ large m r)) ∧
        ∀ α : unitInterval, 0 < (α : ℝ) → InputsExist.{u} α ∧
          ∀ (S T : Type u) [MeasurableSpace S] [MeasurableSpace T]
            (P : Measure S) (Q : Measure T) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
            (N : S → Counts) (B : S → Cell.Bits) (M : T → Counts) (D : T → Cell.Bits),
            MarkedClocks α P N B → MarkedClocks α Q M D →
            let X := fun ω => localData J s t id (N ω) (B ω)
            let Y := fun ω => localData J s t (rep L) (M ω) (D ω)
            let F := {ω | line (N ω) (B ω)}
            let G := {ω | small (M ω) (D ω)}
            let H := {ω | large (M ω) (D ω)}
            Measurable X ∧ Measurable Y ∧ IdentDistrib X Y P Q ∧
            NullMeasurableSet F P ∧ MeasurableSet G ∧ MeasurableSet H ∧
            (F =ᵐ[P] X ⁻¹' E) ∧ (G =ᵐ[Q] Y ⁻¹' E) ∧ (H =ᵐ[Q] Y ⁻¹' E) ∧
            P F = Q G ∧ P F = Q H

end TetrominoDeposition.Ring
