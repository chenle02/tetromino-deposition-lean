/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.GeneratorSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A K : Finset ℤ} {i j : ℤ} {p : Tag} {u t r θ : ℝ}

variable {F G : Profile ℝ → ℝ} {T : ℝ}

/-- Exact contribution of all cases except two or more launches. -/
def singleTerm (k m d r : ℝ) := Real.exp (-k*r) * (m + r * (d + k*m))

def errorSet (N : Ω → Counts) (B : Ω → Bits) (A : Finset ℤ) (t r : ℝ) :=
  latestRecord N B t ⁻¹' multipleSet (halo A) r.toNNReal

lemma error_mass (h : MarkedClocks α P N B) (A : Finset ℤ) (t : ℝ) (hr : 0 ≤ r) :
    P.real (errorSet N B A t r) ≤ ((halo A).card * r)^2 := by
  simpa only [errorSet,latestRecord,Real.coe_toNNReal r hr] using
    multiple_bound (cell_inputs h) (halo A) r.toNNReal t.toNNReal

lemma small_window (hg : LocalTest A G) (h : MarkedClocks α P N B)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (u : ℝ)
    (hy : ∀ p, LocalTest (neighbours p A) (G ∘ siteLaunch u p)) :
    let E := readMean P N B u
    let d := localGenerator α u A (fun F => E F t) G
    E G (t+r) = (∫ ω in errorSet N B A t r, G (scoreProfile N B u (t+r) ω) ∂P) +
      singleTerm (halo A).card (E G t) d r := by
  let K := halo A
  let E := fun F => readMean P N B u F t
  let c := voidProb K r.toNNReal
  have hi : Integrable (fun ω => G (scoreProfile N B u (t+r) ω)) P :=
    hg.integrable h u _
  have e := split_integral (R:=latestRecord N B t) (after_meas (cell_inputs h) t.toNNReal) hi (halo A) r.toNNReal
  have hs := Finset.sum_congr (s₁:=tags (halo A)) rfl
    (fun p hp => single_contribution hg h ht hr u hp (hy p))
  change readMean P N B u G (t+r) = _
  refine e.trans ?_
  rw [quiet_contribution hg h ht hr u,hs]
  have hsum := generator_sum hg α u (c*r) E
  unfold c K E at hsum
  rw [hsum]
  simp only [voidProb,Real.coe_toNNReal r hr,singleTerm,errorSet]
  ring

end TetrominoDeposition.Cell
