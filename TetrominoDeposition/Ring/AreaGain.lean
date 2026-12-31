/-
Le Chen. Area gained at every launch and a lower bound on speed. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.GainBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ring

open Graphical

lemma width_le_area (g : Mark) : Landing.width g ≤ (piece g.1).card := by
  revert g
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma area_diagonal : ∀ g : Mark,
    ((piece g.1).card : ℤ) ≤ ∑ j ∈ footprint g, weight g j j := by
  decide

variable {L : ℕ} [NeZero L] {a : Letter L}

/-- Sum the diagonal rewards. Only covered columns need distinct residues. -/
lemma area_gain (ha : Landing.width a.2 < L) (f : Surface L) :
    ((piece a.2.1).card : ℝ) ≤ massHeight (launch f a) - massHeight f := by
  let s := (footprint a.2).image (fun j : ℤ => a.1 + j)
  calc
    _ ≤ ∑ j ∈ footprint a.2, (weight a.2 j j : ℝ) := by
      rw [← Int.cast_sum, ← Int.cast_natCast]
      exact Int.cast_le.mpr (area_diagonal a.2)
    _ ≤ ∑ j ∈ footprint a.2, (launch f a (a.1+j) - f (a.1+j)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [on_foot ha hj]
      exact le_sub_iff_add_le'.mpr ((Cell.real_row hj (fun c => f (a.1+c))).2
        (mem_image_of_mem _ (step_bounds _ _ hj).1))
    _ = ∑ x ∈ s, (launch f a x - f x) := by
      unfold s
      have hs : Set.InjOn (fun j : ℤ => a.1+j) (footprint a.2 : Set ℤ) :=
        Landing.ring_separate a.1 ha
      rw [Finset.sum_image hs]
    _ ≤ _ := by
      unfold massHeight
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        fun x _ _ => sub_nonneg.mpr (launch_grows ha f x)

variable {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℕ → Letter L}

lemma area_le_increment (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (n : ℕ) :
    (∫ g : Mark, ((piece g.1).card : ℝ) ∂μ) ≤ increment L μ n := by
  have hs : HasLaw Prod.snd μ (letterLaw L μ) := measurePreserving_snd.hasLaw
  have hd := hs.comp (h.2.2 n)
  have hi : Integrable (fun g : Mark => ((piece g.1).card : ℝ)) μ := Integrable.of_finite
  rw [increment_difference h h]
  refine (hd.integral_comp hi.aestronglyMeasurable).symm.trans_le
    (integral_mono_ae (hd.integrable_comp hi) ((prefix_integrable h (n+1) massHeight).sub'
      (prefix_integrable h n massHeight)) ?_)
  filter_upwards [h.fits_ae ha] with ω hw
  have hf := hw (n+1)
  rw [List.range_succ,List.map_append,List.map_singleton] at hf
  change ((piece (Z ω n).2.1).card : ℝ) ≤
    massHeight (height (Z ω) (n+1)) - massHeight (height (Z ω) n)
  unfold height
  rw [List.range_succ,List.map_append,List.map_singleton,run_snoc]
  exact area_gain (a := Z ω n) (fits_snoc hf).2 _

variable [IsProbabilityMeasure P]

lemma area_le_step (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (n : ℕ) :
    (∫ g : Mark, ((piece g.1).card : ℝ) ∂μ) / (L : ℝ) ≤
      expectedHeight L μ (n+1) - expectedHeight L μ n := by
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  rw [div_le_iff₀ hl,mul_comm,← increment_eq_expectedHeight ha h]
  exact area_le_increment ha h n

lemma area_expectedHeight (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (n : ℕ) :
    (n : ℝ) * ((∫ g : Mark, ((piece g.1).card : ℝ) ∂μ) / (L : ℝ)) ≤
      expectedHeight L μ n := by
  induction n with
  | zero => simpa only [Nat.cast_zero,zero_mul] using (expectedHeight_bounds ha h 0).1
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add ih le_rfl).trans (le_sub_iff_add_le'.mp (area_le_step ha h n))

lemma area_le_launchSpeed (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) :
    (∫ g : Mark, ((piece g.1).card : ℝ) ∂μ) / (L : ℝ) ≤ launchSpeed L μ := by
  have hs := (unit_speed ha h).2.1 1 0
  rw [column_expectation ha h,Nat.cast_one,mul_one] at hs
  exact (area_le_step ha h 0).trans
    ((sub_le_self _ (expectedHeight_bounds ha h 0).1).trans hs)

end TetrominoDeposition.Ring
