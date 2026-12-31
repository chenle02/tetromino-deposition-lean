/-
Le Chen. P:sh-cuts, Chapter 20. The X1b mean equality lets the second moment differences
telescope as variance differences.
-/
module

public import TetrominoDeposition.Sh.RightSite.Moments

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Sh
open Graphical Anchor Vacancy

universe u

namespace Cuts

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {A : Sources} {j : ℤ}

omit [IsProbabilityMeasure P] in
lemma x_nonneg (P : Measure Ω) (N : Ω → Counts) (T : Time) (A : Sources) (j : ℤ) (r : ℝ) :
    0 ≤ x P N T A j r := by
  unfold x mass X Vacancy.weight price
  refine integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => ?_
  unfold gain
  split
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  · exact le_rfl

def gap (N : Ω → Counts) (T : Time) (A : Sources) (r : ℝ) (j : ℤ) (ω : Ω) :=
  delta (N ω) T A (single j r)

/-- X1b at a singleton. Retain the equal means in the variance form
of the increment for the summation step. -/
lemma right_law (hX : AnchorVacancyLaws.{u}) (hc : Clocks P N) (ht : 0 < T)
    (hj : ∀ i, A.site i < j) (r : ℝ) :
    RightLaw P N T A j r ∧
    2 * x P N T A j r =
      variance (gap N T A r (j+1)) P - variance (gap N T A r j) P := by
  have hs : Separated A (single j r) := fun i _ => hj i
  obtain ⟨_,⟨hd,hl,hm,hx,he⟩,hs',hy,hp⟩ :=
    (hX.2.2 Ω P N hc T ht).2 A (single j r) hs
  have ht' := next_law hc T A j r
  have hn : MemLp (gap N T A r (j+1)) 2 P := ht'.memLp_iff.mp hl
  have hm' : (∫ ω, gap N T A r (j+1) ω ∂P) = ∫ ω, gap N T A r j ω ∂P :=
    ht'.integral_eq.symm.trans hm
  have he' : 2 * x P N T A j r =
      (∫ ω, gap N T A r (j+1) ω ^ 2 ∂P) - ∫ ω, gap N T A r j ω ^ 2 ∂P := by
    unfold x gap
    rw [he,ht'.sq.integral_eq]
    ring
  refine ⟨⟨hd,hn,hx,hy,x_nonneg _ _ _ _ _ _,he',hs',hp⟩,?_⟩
  change MemLp (gap N T A r j) 2 P at hd
  rw [variance_eq_sub hn,variance_eq_sub hd,hm',sub_sub_sub_cancel_right]
  exact he'

/-- The variance at d can be bounded using any deterministic center.
Use the difference of the two maximal offers. -/
lemma endpoint (hc : Clocks P N) {d : ℕ} (ha : ∀ i, A.site i ∈ Icc (-(d : ℤ)) 0)
    {r K : ℝ} (hm : MemLp (gap N T A r d) 2 P)
    (hi : Integrable (fun ω => Gaussian.oscillation d 0 (field T (N ω)) ^ 2) P)
    (hb : (∫ ω, Gaussian.oscillation d 0 (field T (N ω)) ^ 2 ∂P) ≤ K * d) :
    variance (gap N T A r d) P ≤ 4 * (K * d) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image _ A.offer (indices A)
  let b := A.offer k - r
  have hz : MemLp (fun ω => gap N T A r d ω - b) 2 P := hm.sub (memLp_const b)
  have hv := variance_le_expectation_sq hz.aestronglyMeasurable
  rw [variance_sub_const hm.aestronglyMeasurable] at hv
  refine hv.trans ((integral_mono_ae hz.integrable_sq (hi.const_mul 4) ?_).trans ?_)
  · filter_upwards [(depth_and_good hc).2] with ω hn
    exact gap_bound hn T A r ha k (fun i => hk i (Finset.mem_univ i))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)

end Cuts

open Cuts

/-- B1 from X1b and the flat part of V1. -/
theorem anchorRightSite (hX : AnchorVacancyLaws.{u}) (hV : ∃ C, AnchorFlatMoments.{u} C) :
    AnchorRightSite.{u} := by
  obtain ⟨K,hK,hosc⟩ := field_oscillation hV
  refine ⟨2*K,by positivity,?_⟩
  intro Ω _ P _ N hc T ht A r
  refine ⟨fun _ hj => (right_law hX hc ht hj r).1,?_⟩
  intro d hd ha
  let V := fun j : ℕ => variance (gap N T A r j) P
  have hs (j : ℕ) (hj : 1 ≤ j) : ∀ i, A.site i < (j : ℤ) := by
    intro i
    exact (ha i).2.trans_lt (by omega)
  have he : 2 * (∑ j ∈ Finset.Ico 1 d, x P N T A j r) = V d - V 1 := by
    rw [Finset.mul_sum,← Finset.sum_Ico_sub V hd]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hh := (right_law hX hc ht (hs j (Finset.mem_Ico.mp hj).1) r).2
    simp only [V,Nat.cast_add,Nat.cast_one]
    exact hh
  obtain ⟨hi,hb⟩ := hosc Ω P N hc T ht d hd
  have hu : V d ≤ 4 * (K * d) :=
    endpoint hc ha (right_law hX hc ht (hs d hd) r).1.1 hi hb
  have hl : 0 ≤ V 1 := variance_nonneg _ _
  linarith only [he,hu,hl]

end TetrominoDeposition.Sh
