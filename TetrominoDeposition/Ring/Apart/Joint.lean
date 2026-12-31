/-
Le Chen. The return and absence of an escape on a decreasing local event. Book L:rc-apart,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Apart.ExitReader
public import TetrominoDeposition.Cell.EitherPair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Separation

open Graphical Lift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits}

/-- A return may depend on the escape test. Only its independence
from the low event is required. -/
private lemma overlap {F G D : Set Ω} (m : MeasurableSet (F ∩ D))
    (hg : 9/10 ≤ P.real G) (hi : P.real (F ∩ G) = P.real F * P.real G)
    (hd : P.real F * (9/10) ≤ P.real (F ∩ D)) :
    8/10 * P.real F ≤ P.real ((F ∩ G) ∩ (F ∩ D)) := by
  have hu : P.real ((F ∩ G) ∪ (F ∩ D)) ≤ P.real F :=
    measureReal_mono (union_subset inter_subset_left inter_subset_left)
  have he := measureReal_union_add_inter (μ := P) (s := F ∩ G) m
  linarith only [hu,he,hd,hi,mul_le_mul_of_nonneg_left hg (measureReal_nonneg (μ := P) (s := F))]

lemma joint {L : ℕ} [NeZero L] {r : Time} {v : Visit} {h η : ℝ}
    {A : Set Cell.ClockField} {G : Set Ω}
    (hm : MarkedClocks α P N M) (ma : MeasurableSet A)
    (ha : Cell.MonotoneByInsertion P α (Cell.clocksOf N M) false A)
    (hp : η ≤ P.real (Cell.clocksOf N M ⁻¹' A))
    (hg : 9/10 ≤ P.real G)
    (hi : P.real ((Cell.clocksOf N M ⁻¹' A) ∩ G) = P.real (Cell.clocksOf N M ⁻¹' A) * P.real G)
    (he : P.real {ω | onRing L r v h (N ω) (M ω)} ≤ 1/10) :
    let F := Cell.clocksOf N M ⁻¹' A
    8/10 * η ≤ P.real ((F ∩ G) ∩ (F ∩ (Cell.clocksOf N M ⁻¹' (escape L r v h)ᶜ))) := by
  intro F
  have eq : Cell.clocksOf N M ⁻¹' escape L r v h =ᵐ[P]
      {ω | onRing L r v h (N ω) (M ω)} := by
    filter_upwards [regular_ae hm.1] with ω hn
    exact escape_iff L hn (M ω) r v h
  have me := escape_meas L r v h
  have mx := Cell.clocks_meas hm
  have hd : 9/10 ≤ P.real (Cell.clocksOf N M ⁻¹' (escape L r v h)ᶜ) := by
    rw [preimage_compl,probReal_compl_eq_one_sub (mx me),measureReal_congr eq]
    linarith only [he]
  have hc := Cell.same_direction hm ma me.compl ha (no_escape_decreasing _ _ _ _ _ _ _)
  dsimp only at hc
  rw [preimage_inter] at hc
  exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8/10)).trans
    (overlap ((mx ma).inter (mx me.compl)) hg hi
      ((mul_le_mul_of_nonneg_left hd measureReal_nonneg).trans hc))

end TetrominoDeposition.Ring.Separation
