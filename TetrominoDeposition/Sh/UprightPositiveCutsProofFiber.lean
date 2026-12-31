/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Project a jointly measurable bad event to the
physical sample. The exception consists of cuts and samples for which almost every auxiliary
sample is bad. The bound is sectionwise, for every fixed cut. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofTransfer
public import TetrominoDeposition.Exchange.TimesBulk

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma exceptional {E : Set (Cut × Ω × Ω)} {ρ K : ℝ} {d : Data}
    (he : MeasurableSet E)
    (hp : ∀ o ∈ bulk d.n d.H ρ, (P.prod P).real {x | (o,x) ∈ E} ≤ K*d.n^(-20:ℝ)) :
    ∃ F, Rare ρ K d P F ∧
      ∀ o ∈ bulk d.n d.H ρ, ∀ ω, (o,ω) ∉ F → ∃ y, (o,y,ω) ∉ E := by
  let K₀ : Cut × Ω → ℝ≥0∞ := fun z => P {y | (z.1,y,z.2) ∈ E}
  have hk : Measurable K₀ := by
    have ht : Measurable (fun z : (Cut × Ω) × Ω => (z.1.1,z.2,z.1.2)) :=
      measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
    exact measurable_measure_prodMk_left (ht he)
  let F := (bulk d.n d.H ρ ×ˢ (univ : Set Ω)) ∩ {z | 1 ≤ K₀ z}
  have hf : MeasurableSet F := ((Exchange.bulk_meas _ _ _).prod MeasurableSet.univ).inter
    (measurableSet_le measurable_const hk)
  refine ⟨F,⟨hf,inter_subset_left,?_⟩,?_⟩
  · intro o ho
    have hm : Measurable (Prod.mk o : Ω → Cut × Ω) := measurable_const.prodMk measurable_id
    have ht : Measurable (Prod.mk o : Ω × Ω → Cut × Ω × Ω) :=
      measurable_const.prodMk measurable_id
    refine le_trans ?_ (hp o ho)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    change P (Prod.mk o ⁻¹' F) ≤ (P.prod P) (Prod.mk o ⁻¹' E)
    rw [Measure.prod_apply_symm (ht he),← one_mul (P _),← setLIntegral_const,
      ← lintegral_indicator (hm hf)]
    apply lintegral_mono
    intro ω
    by_cases hω : ω ∈ Prod.mk o ⁻¹' F
    · rw [indicator_of_mem hω]
      exact hω.2
    · rw [indicator_of_notMem hω]
      exact bot_le
  · intro o ho ω hout
    by_contra! hn
    apply hout
    refine ⟨⟨ho,mem_univ _⟩,?_⟩
    change 1 ≤ P {y | (o,y,ω) ∈ E}
    rw [show {y | (o,y,ω) ∈ E} = univ from eq_univ_of_forall hn,measure_univ]

end TetrominoDeposition.Sh.Upright.Refill.First
