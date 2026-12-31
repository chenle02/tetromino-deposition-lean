/-
Le Chen. The changes of one box at a time. Statement only: the interface between the
sampling and the deterministic part of the proof (Tuned, Grouped, Join). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.LinesTarget
public import TetrominoDeposition.Shells.Lines.Actual
public import TetrominoDeposition.Shells.Lines.Returns

@[expose] public section
noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Graphical (Counts)
open Variables (Scales Shape)
open Diameter (Region)
open Interior (CostComparison)
open Insertion

/-- The box i has the panel [b i,b i+s], the centre z i, the site c i of the return and
the level e i. All boxes are changed with the same seeds, each one alone. The constants
A and R come before the gains H, and the scale s after them. The failure set T comes
before the law θ, so that one set serves all coupled systems. Off T each single change
applies, gives its return, and has the cost estimate of its panel with the parameter
U (e i). -/
def SingleChanges.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∀ (F : Shape) (ε C : ℝ) (κ : ℕ), 1 ≤ C →
    -- the inner clause of Costs.SlabCosts
    (∀ T : ℝ, 1 ≤ T → ∀ a y u : ℝ, 1 ≤ u →
      ∃ A : Set AxisZ, MeasurableSet A ∧ (Region.mk a (a+T) univ).Local (fun X => X ∈ A) ∧
        P.real {ω | f ω ∉ A} ≤ C*Real.exp (-u) ∧
        ∀ X, RegularAxis X → (∀ z, ¬ Launch X a z ∧ ¬ Launch X (a+T) z) → X ∈ A →
          CostComparison S (v 0) F ε C κ a T y u X) →
    ∃ A R : ℝ, 0 < A ∧ 0 < R ∧ ∀ H : Bool → ℝ, (∀ l, 1 ≤ H l) → ∀ᶠ s : ℝ in atTop,
      ∀ (I : Type) [Fintype I] (b z : I → ℝ) (c : I → ℤ) (e : I → Bool) (lo hi : ℝ),
        (∀ i, lo ≤ b i ∧ b i+s ≤ hi) →
        ∃ (read : Reader) (k : Request → Rule) (r : I → Request) (o : I → Origin),
          Extraction read ∧ FiniteChanges.{u} P f (P.map f) read k r ∧
          (∀ i, 0 < (r i).band.span ∧ ∀ t y, Inside (r i).band (o i) t y →
            t ∈ Ioo (b i+3*s/8) (b i+3*s/8+s/4) ∧ y ∈ siteWindow (c i) (R*S.W s)) ∧
          (∀ i, (mass (P.map f) read (r i))⁻¹ ≤ ENNReal.ofReal (Real.exp (A*H (e i)^2))) ∧
          ∀ (η : ℝ) (U : Bool → ℝ), 0 < η → (∀ l, 1 ≤ U l) →
            (∀ l, Real.log (Fintype.card I*C/η)+A*H l^2 ≤ U l) →
            ∃ T : Set (Clock × Seeds I), MeasurableSet T ∧
              (∀ X Y : Clock, Agree (Region.mk lo hi univ) X.1 Y.1 → ∀ x,
                ((X,x) ∈ T ↔ (Y,x) ∈ T)) ∧
              (∀ θ : Measure Clock, θ.map Subtype.val = P.map f →
                (θ.prod (uniforms I)).real T ≤ η) ∧
              ∀ X x, (X,x) ∉ T → ∀ i, let Z := act read k r o X (x,{i})
                Applies read k r o {i} X.1 x ∧
                Return (v 0) (b i+3*s/8) (s/4) (R*S.W s) (H (e i)*S.B s) (c i) Z.1 ∧
                CostComparison S (v 0) F ε C κ (b i) s (z i) (U (e i)) Z.1

/-- The single changes for the clocks, velocity and scale of X09, from the gain in a box. -/
def SingleSupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored N B
      let f := Prod.map h h
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v → Diameter.ConfinedGain ((P.prod P).map f) S (v 0) →
        SingleChanges (P.prod P) f S v

end TetrominoDeposition.Shells.Lines
