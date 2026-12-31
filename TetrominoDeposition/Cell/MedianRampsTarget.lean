/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ResampleAndTranslateTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {Ω : Type*} [MeasurableSpace Ω]

/-- True for the upper side, false for the lower side. -/
def fromMedian (b : Bool) (m x : ℝ) := if b then x-m else m-x

def rampTail (b : Bool) (m z q x : ℝ) :=
  let h := max (fromMedian b m x-(1-1/q)*z) 0
  if b then h else -h

def sideMass (P : Measure Ω) (F : Ω → ℝ) (b : Bool) (m z : ℝ) :=
  P.real {ω | z < fromMedian b m (F ω)}

def sideRatio (P : Measure Ω) (F : Ω → ℝ) (B : ℝ → ℝ) (q : ℝ)
    (b : Bool) (m z : ℝ) :=
  z*(sideMass P F b m z)^(1/q)/B z

def rampLevel (P : Measure Ω) (F : Ω → ℝ) (B : ℝ → ℝ) (b : Bool)
    (m z q r A C S : ℝ) :=
  let π := r^(-q)
  0 < z ∧ sideMass P F b m z = π ∧
  (∀ b' : Bool, ∀ x : ℝ, 0 < x →
    (1-1/q)*sideRatio P F B q b' m x ≤ sideRatio P F B q b m z) ∧
  r*B z/(3*A) ≤ z ∧ S/(10*A^2) ≤ z ∧
  ∀ i ∈ Set.Icc (1:ℕ) 3, sideMass P F b m ((1-(i:ℝ)/q)*z) ≤ C*π

def rampMoment (P : Measure Ω) (G : Ω → ℝ) (z q π C S : ℝ) :=
  MemLp G 2 P ∧ 1/2 ≤ P.real {ω | G ω = 0} ∧
  π*z^2/(2*q^2) ≤ variance G P ∧ (∫ ω, (G ω)^2 ∂P) ≤ C*S^2*π

/-- On the set where the change exceeds M, bound the mass and the
first and second absolute moments. The second norm is squared. -/
def excessMoments (P : Measure Ω) (D : Ω → ℝ) (M R π C S : ℝ) :=
  let E := {ω | M < |D ω|}
  P.real E ≤ R^(-(10000:ℝ))*π ∧
  (∫ ω in E, (D ω)^2 ∂P) ≤ C*R^(-(8000:ℝ))*S^2*π ∧
  (∫ ω in E, |D ω| ∂P) ≤ C*R^(-(8000:ℝ))*S*π

def changeRamp (P : Measure Ω) (F G F' G' : Ω → ℝ) (M R π C S : ℝ) :=
  excessMoments P (F-F') M R π C S ∧ excessMoments P (G-G') M R π C S ∧
    (∫ ω, (G ω-G' ω)^2 ∂P) ≤ C*π*M^2

def shiftRamp (P : Measure Ω) (G : Ω → ℝ) (L : ℕ → Ω → ℝ)
    (j : ℕ) (A π C S U : ℝ) :=
  (∀ i < j,
    (∫ ω, |G ω-L i ω| ∂P) = 2*((∫ ω, max (G ω) (L i ω) ∂P)-(∫ ω, G ω ∂P)) ∧
    (∫ ω, |G ω-L i ω| ∂P) ≤ C*A*U*π) ∧
  ∑ i ∈ Finset.range j, (∫ ω, (G ω-L i ω)^2 ∂P) ≤ C*A^(-(590:ℝ))*S^2*π

end Chord

open Chord

/-- Conditional on the margin and envelope. Under failure of the
desired median estimate, select one side and level for all comparisons. -/
def MedianRamps.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M)
      ∀ a c : ℝ, 0 < a → 0 < c → leftRate v a < (α:ℝ) →
        (∀ d ∈ Ioc (0:ℝ) 1, leftRate v a+c*d^2 ≤ leftRate v (a+d)) →
        ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ H : ℝ in atTop,
          let A := base H
          let R := periodRatio H
          let q := momentOrder H
          ∀ᶠ X : ℝ in atTop, ∀ T : Time, (T:ℝ) = X →
            ∀ K ζ : ℝ, 1 ≤ K → 0 < ζ → ζ ≤ 1 →
            let h := powers H K ζ
            K ∈ usable P N M h a q →
            ∀ u : ℝ, |u| < a → heightScale h v a u T 1 ≤ (T:ℝ)^((1:ℝ)/2+h.δ) →
              let D := fun ω => (N ω,marks (M ω))
              let F := recordScore T u ∘ D
              let B := envelope h v a u T
              ∀ m : ℝ, isMedian P F m →
                (∃ x : ℝ, 0 < x ∧ A⁻¹ < x*(P.real {ω | x < |F ω-m|})^(1/q)/B x) →
                ∃ (b : Bool) (z r : ℝ),
                  let Φ := rampTail b m z q
                  let G := Φ ∘ F
                  let S := fun t => heightScale h v a u t r
                  let W := fun t => widthScale h v a u t r
                  let π := r^(-q)
                  Relevant h v a u T r ∧ rampLevel P F B b m z q r A C (S T) ∧
                  rampMoment P G z q π C (S T) ∧
                  (∀ s : Time, (T:ℝ)/R ≤ (s:ℝ) → ∀ i j : ℕ, i < j → (j:Time)*s = T →
                    let t := (i:Time)*s
                    ∀ (N' : Ω → Counts) (M' : Ω → Bits), MarkedClocks α P N' M' →
                      let D' := fun ω => (N' ω,marks (M' ω))
                      let F' := recordScore T u ∘ D'
                      (∀ᵐ ω ∂P, clipRecord 0 t (D ω) = clipRecord 0 t (D' ω) ∧
                        clipRecord (t+s) (T-(t+s)) (D ω) = clipRecord (t+s) (T-(t+s)) (D' ω)) →
                      changeRamp P F G F' (Φ ∘ F') (A^2*S s) R π C (S T)) ∧
                  ∀ s l d : Time, (T:ℝ)/R ≤ (l:ℝ) → (s:ℝ) = (l:ℝ)*A^2000 →
                    (d:ℝ) = (l:ℝ)*A^800 → ∀ j : ℕ, 0 < j → (j:Time)*s = T →
                    ∀ k : ℤ, |(k:ℝ)| ≤ A^300*(⌈W l⌉₊:ℝ) →
                      let L := fun i : ℕ => Φ ∘ recordScore T u ∘ slideRecord ((i:Time)*s) s k ∘ D
                      shiftRamp P G L j A π C (S T) (S d)

end TetrominoDeposition.Cell
