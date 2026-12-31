/-
Le Chen. The junction on a maximizing path. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JunctionBudget
public import TetrominoDeposition.Cell.JunctionSplit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace Junction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {g : ℝ → ℝ} {h : TailParameters}
  {n : Counts} {b : Marks} {T d : Time} {x : ℤ} {a u ν p q R A S W w L : ℝ}

omit [IsProbabilityMeasure P] in
lemma point (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits)
    (ω : Ω) (ho : good (N ω)) (hd : exactDepth (N ω))
    (hv : ConvexOn ℝ univ (velocity P N (marks ∘ M)))
    (he : ∀ y, velocity P N (marks ∘ M) (-y) = velocity P N (marks ∘ M) y)
    (hu : |u| < a) (ht : 0 < (T:ℝ)) (hs : 0 < S)
    (hn : supportedAt (velocity P N (marks ∘ M)) u ν)
    (hw : optimalSplit (N ω) (marks (M ω)) u d T x p) :
    let g := velocity P N (marks ∘ M)
    let F := scoreFromZero N (marks ∘ M) .output u
    p ≤ lastValue N M d T u ω ∧
    S/2*(|(x:ℝ)-ν*T|/width g a T u S) ≤ budget P N M a u S d T ω + F x d ω - (d:ℝ)*g u := by
  intro g F
  refine ⟨by simpa only [lastValue,sub_self,zero_mul,add_zero] using last_score ho hd hw.1 u,?_⟩
  let E := ∑ w ∈ tests g a u T S, lastError N M g d T w ω
  have hl (w : ℝ) (hi : w ∈ tests g a u T S) :
      tiltGain g u w T x ≤ E+(T:ℝ)*g u-p := by
    have hy : lastValue N M d T w ω - (T:ℝ)*g w ≤ E :=
      (le_abs_self _).trans (Finset.single_le_sum
        (f:=fun z => lastError N M g d T z ω) (fun _ _ => abs_nonneg _) hi)
    have hz : p+(w-u)*(x:ℝ) ≤ lastValue N M d T w ω := last_score ho hd hw.1 w
    unfold tiltGain
    linarith only [hy,hz]
  have hr := distance hv he hu ht hs hn hl
  have hf : F 0 (d+T) ω = F x d ω + p := hw.2
  have hb : -(F 0 (d+T) ω - ((d:ℝ)+(T:ℝ))*g u) ≤ |scoreError P N M (d+T) u 0 ω| := by
    rw [← NNReal.coe_add]
    exact neg_le_abs _
  change _ ≤ S/2 + |scoreError P N M (d+T) u 0 ω| + E + F x d ω - (d:ℝ)*g u
  linarith only [hf,hb,hr]

end Junction

end TetrominoDeposition.Cell
