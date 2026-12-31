/-
Le Chen. On the restricted interval both tilts act by the same linear function. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureError
public import TetrominoDeposition.Endgame.CurvatureFixedTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} {D : LocalData Ω} {ω : Ω} {t r k : ℕ}
  {ν : Gaussian.Law} [IsProbabilityMeasure ν]

lemma limited_section (hn : good (D.N ω)) (t r : ℕ) :
    Measurable (fun X : Profile ℝ => limited .start 0 r (D.N ω) (D.A ω) t X) := by
  have he : (fun X : Profile ℝ => limited .start 0 r (D.N ω) (D.A ω) t X) =
      (fun X => readValue .start t 0 r (D.N ω) (D.A ω) X) :=
    funext fun X => (read_eq hn (Nat.cast_nonneg r)).symm
  rw [he]
  exact read_meas measurable_const measurable_const measurable_id _ _ _ _

lemma clip_section (hn : good (D.N ω)) (t r : ℕ) :
    Measurable (fun X : Profile ℝ => clip D t r (ω,X)) :=
  (((limited_section hn t r).sub measurable_const).sub
    (measurable_pi_apply 0)).max measurable_const

lemma inner_site {q : Trail} (h : Within .start 0 r q) :
    |q.2.1| ≤ (r : ℤ) := by
  change |(q.2.1 : ℝ) - (↑(0 : ℤ) : ℝ)| ≤ (r : ℝ) at h
  rw [Int.cast_zero, sub_zero] at h
  exact_mod_cast h

lemma clip_tilt (hk : r ≤ k) (p : ℝ) (X : Profile ℝ) :
    clip D t r (ω,shifted k p X) = clip D t r (ω,shifted r p X) := by
  have he : limited .start 0 r (D.N ω) (D.A ω) t (shifted k p X) =
      limited .start 0 r (D.N ω) (D.A ω) t (shifted r p X) := by
    unfold limited
    apply congrArg sSup
    apply Set.image_congr
    intro q hq
    have hi := inner_site hq.2
    unfold Endgame.offer
    rw [shifted, shifted, overlap_symm hi, overlap_symm (hi.trans (by exact_mod_cast hk) :
      |q.2.1| ≤ (k : ℤ))]
  simp only [clip, innerGain, he]
  simp [shifted]

lemma clip_shift_le (hn : good (D.N ω)) (t r : ℕ) (p : ℝ) (X : Profile ℝ) :
    clip D t r (ω,shifted r p X) ≤ clip D t r (ω,X) + |p| * r := by
  have he : limited .start 0 r (D.N ω) (D.A ω) t (shifted r p X) ≤
      limited .start 0 r (D.N ω) (D.A ω) t X + |p| * r := by
    obtain ⟨q,hq,hv⟩ := (limited_max (b := D.A ω) hn (Nat.cast_nonneg r) .start
      t 0 (shifted r p X)).1
    have hh := (limited_max (b := D.A ω) hn (Nat.cast_nonneg r) .start t 0 X).2
      (mem_image_of_mem _ hq)
    have hi := inner_site hq.2
    have hi' : |(q.2.1 : ℝ)| ≤ (r : ℝ) := by exact_mod_cast hi
    have hj := (le_abs_self (p * (q.2.1 : ℝ))).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hi' (abs_nonneg p)))
    rw [← hv, Endgame.offer, shifted, overlap_symm hi]
    unfold Endgame.offer at hh
    linarith only [hh, hj]
  have hz : shifted r p X 0 = X 0 := by simp [shifted]
  apply max_le
  · apply le_trans _ (add_le_add (le_max_left (innerGain D t r (ω,X)) _) (le_refl _))
    unfold innerGain
    simp only [hz]
    linarith only [he]
  · exact (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))

lemma shifted_clip_int (hn : good (D.N ω))
    (hf : MemLp (fun X => clip D t r (ω,X)) 2 ν) (hk : r ≤ k) (p : ℝ) :
    Integrable (fun X => clip D t r (ω,shifted k p X)) ν := by
  have hm : Measurable (shifted k p) := Measurable.of_eval fun i =>
    (measurable_pi_apply i).add measurable_const
  refine ((hf.integrable one_le_two).norm.add
    (integrable_const (|p| * r + |D.B t * (r / D.width t)|))).mono'
    ((clip_section hn t r).comp hm).aestronglyMeasurable ?_
  filter_upwards with X
  simp only [Pi.add_apply, Real.norm_eq_abs, clip_tilt hk]
  apply abs_le.mpr
  constructor
  · apply le_trans _ (le_max_right _ _)
    linarith only [le_abs_self (D.B t * (r / D.width t)), abs_nonneg (clip D t r (ω,X)),
      show 0 ≤ |p| * (r : ℝ) by positivity]
  · exact (clip_shift_le hn t r p X).trans
      (add_le_add (le_abs_self _) (le_add_of_nonneg_right (abs_nonneg _)))

end TetrominoDeposition.Endgame.Curvature
