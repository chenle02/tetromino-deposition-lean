/-
Le Chen. S6 insertion. Closed finite-dimensional marginal conditions. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.CubeFinite
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Insertion

abbrev CubeBits (J : Type) := J → Bool
abbrev CubePairs (J : Type) := CubeOrdered (CubeBits J)

variable {J : Type}

def cubeFirst (w : CubePairs J) : CubeBits J := w.val.1
def cubeSecond (w : CubePairs J) : CubeBits J := w.val.2

lemma cube_first_cont : Continuous (cubeFirst (J := J)) := continuous_subtypeVal.fst

lemma cube_second_cont : Continuous (cubeSecond (J := J)) := continuous_subtypeVal.snd

def cubeSlice (I : Finset J) (x : CubeBits J) (i : I) : Bool := x i

lemma cube_slice_cont (I : Finset J) : Continuous (cubeSlice I) :=
  continuous_pi fun i => continuous_apply i.val

/-- A specified marginal on a finite set of coordinates. -/
def CubeFit (μ : Measure (CubeBits J)) (p : CubePairs J → CubeBits J)
    (I : Finset J) (ρ : ProbabilityMeasure (CubePairs J)) : Prop :=
  (ρ : Measure _).map (cubeSlice I ∘ p) = μ.map (cubeSlice I)

variable [Countable J] {μ : Measure (CubeBits J)} {p : CubePairs J → CubeBits J}
  {ρ : ProbabilityMeasure (CubePairs J)}

lemma CubeFit.mono {I K : Finset J} (h : CubeFit μ p K ρ) (hp : Continuous p)
    (hi : I ⊆ K) : CubeFit μ p I ρ := by
  classical
  let q : CubeBits K → CubeBits I := fun x i => x ⟨i.val,hi i.property⟩
  have mq : Measurable q := measurable_of_countable _
  unfold CubeFit at h
  have eq := congrArg (fun m : Measure (CubeBits K) => m.map q) h
  change ((ρ : Measure _).map (cubeSlice K ∘ p)).map q =
    (μ.map (cubeSlice K)).map q at eq
  rw [Measure.map_map mq ((cube_slice_cont K).comp hp).measurable,
    Measure.map_map mq (cube_slice_cont K).measurable] at eq
  exact eq

lemma CubeFit.closed [IsProbabilityMeasure μ] (hp : Continuous p) (I : Finset J) :
    IsClosed {ρ | CubeFit μ p I ρ} := by
  have e : {ρ | CubeFit μ p I ρ} =
      {ρ : ProbabilityMeasure (CubePairs J) |
        ρ.map (cubeSlice I ∘ p) = μ.toProbabilityMeasure.map (cubeSlice I)} := by
    ext1 ρ
    exact (Measure.toProbabilityMeasure_inj ((ρ : Measure _).map (cubeSlice I ∘ p))
      (μ.map (cubeSlice I))).symm
  rw [e]
  exact isClosed_eq (ProbabilityMeasure.continuous_map ((cube_slice_cont I).comp hp))
    continuous_const

end TetrominoDeposition.Shells.Insertion
