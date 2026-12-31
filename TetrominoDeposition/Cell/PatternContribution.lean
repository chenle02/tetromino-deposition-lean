/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.PatternUpdate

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

def latestRecord (N : Ω → Counts) (B : Ω → Bits) (t : ℝ) :=
  afterRecord N (marks ∘ B) t.toNNReal

lemma quiet_contribution (hg : LocalTest A G) (h : MarkedClocks α P N B)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (u : ℝ) :
    (∫ ω in latestRecord N B t ⁻¹' quietSet (halo A) r.toNNReal,
      G (scoreProfile N B u (t+r) ω) ∂P) =
    voidProb (halo A) r.toNNReal * readMean P N B u G t := by
  have eq := observation_factor hg h (quiet_meas (halo A) r.toNNReal) u t
  simp only [quiet_mass (cell_inputs h)] at eq
  refine Eq.trans (setIntegral_congr_ae
    ((quiet_meas _ _).preimage (after_meas (cell_inputs h) t.toNNReal)) ?_) eq
  filter_upwards [search_event h.1] with ω hw he
  refine hg.agrees _ _ ?_
  unfold scoreProfile
  rw [Real.toNNReal_add ht hr]
  exact quiet_eq (b:=B ω) (s:=t.toNNReal) hw.1 he u

lemma single_contribution (hg : LocalTest A G) (h : MarkedClocks α P N B)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (u : ℝ) (hp : p ∈ tags (halo A))
    (hy : LocalTest (neighbours p A) (G ∘ siteLaunch u p)) :
    (∫ ω in latestRecord N B t ⁻¹' singleSet (halo A) r.toNNReal p,
      G (scoreProfile N B u (t+r) ω) ∂P) =
    voidProb (halo A) r.toNNReal * r * (intensity α p.2 : ℝ) *
      readMean P N B u (G ∘ siteLaunch u p) t := by
  have eq := observation_factor hy h (single_meas (halo A) r.toNNReal p) u t
  simp only [single_mass (cell_inputs h) hp,Real.coe_toNNReal r hr] at eq
  refine Eq.trans (setIntegral_congr_ae
    ((single_meas _ _ _).preimage (after_meas (cell_inputs h) t.toNNReal)) ?_) eq
  filter_upwards [search_event h.1] with ω hw he
  refine hg.agrees _ _ ?_
  unfold scoreProfile
  rw [Real.toNNReal_add ht hr]
  exact single_eq (p:=p) (b:=B ω) (s:=t.toNNReal) hw.1 he u

end TetrominoDeposition.Cell
