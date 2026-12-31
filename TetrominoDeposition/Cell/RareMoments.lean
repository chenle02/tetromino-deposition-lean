/-
Le Chen. Removing exits from a finite comparison on the line. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.BoxExitTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {n : Counts} {B : Bits} {t : Time} {i j y : ℤ} {p : Race}
  {u a b : ℝ} {w : List Launch} {q k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma rare_bound {f : Ω → ℝ} {s : Set Ω} {r C : ℝ} (hr : 0 < r)
    (hi : Integrable f P) (hj : Integrable (fun ω => f ω ^ 2) P)
    (hb : (∫ ω, f ω ^ 2 ∂P) ≤ C) :
    (∫ ω in s, f ω ∂P) ≤ P.real s * r + C/r := by
  have hm : (∫ ω in s, f ω ∂P) ≤ ∫ ω in s, r + f ω ^ 2 / r ∂P := by
    refine integral_mono hi.integrableOn
      ((integrable_const r).add ((hj.restrict (s:=s)).div_const r)) fun ω => ?_
    change f ω ≤ r + f ω ^ 2 / r
    apply (sub_le_iff_le_add').mp
    rw [le_div_iff₀ hr]
    nlinarith [sq_nonneg (f ω - r), sq_nonneg (f ω), sq_nonneg r]
  rw [integral_add (integrable_const r) ((hj.restrict (s:=s)).div_const r),
    integral_div,setIntegral_const,smul_eq_mul] at hm
  exact hm.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    ((setIntegral_le_integral hj (Eventually.of_forall fun _ => sq_nonneg _)).trans hb) hr.le))

lemma rare_uniform {f : ℕ → ℝ → Ω → ℝ} {E : ℕ → ℝ → Set Ω} {S : ℕ → Set Ω} {C : ℝ}
    (hi : ∀ q b, Integrable (f q b) P)
    (hj : ∀ q b, Integrable (fun ω => f q b ω ^ 2) P)
    (hb : ∀ q b, (∫ ω, f q b ω ^ 2 ∂P) ≤ C)
    (hs : ∀ q b, E q b ⊆ S q)
    (he : Tendsto (fun q => P.real (S q)) atTop (𝓝 0))
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ q : ℕ in atTop, ∀ b : ℝ, (∫ ω in E q b, f q b ω ∂P) < a := by
  have ht : Tendsto (fun r : ℝ => C/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨r,hr,hc⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds ha))).exists
  have hL := (he.mul_const r).add_const (C/r)
  rw [zero_mul,zero_add] at hL
  filter_upwards [hL.eventually (gt_mem_nhds hc)] with q hq b
  refine (rare_bound hr (hi q b) (hj q b) (hb q b)).trans_lt ?_
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right
    (measureReal_mono (hs q b)) hr.le) le_rfl) hq

end Competition

end TetrominoDeposition.Cell
