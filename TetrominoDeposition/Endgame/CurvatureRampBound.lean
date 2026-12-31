/-
Le Chen. Compare the slope change on a fixed interval with the physical slope change. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureBend

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

/-- The proof of the lower estimate uses a deterministic interval in place of the random interval.
On this interval and outside it the clipped slope and the discarded slope are nondecreasing. -/
lemma clamp_bound (r : ℕ) (i : ℤ) : |overlap (-r) r i| ≤ (r : ℝ) := by
  unfold overlap
  exact_mod_cast (show |min (r:ℤ) (max (-r) i) - min (r:ℤ) (max (-r) 0)| ≤ r by
    rw [abs_le]; omega)

lemma clamp_pair (r : ℕ) (i j : ℤ) :
    overlap (-r) r i - overlap (-r) r j ≤ |(i:ℝ) - j| := by
  unfold overlap
  rw [← Int.cast_sub, ← Int.cast_sub i j]
  norm_cast
  rw [abs_eq_max_neg]
  omega

lemma clamp_error {r : ℕ} (hr : 0 < (r:ℝ)) (i : ℤ) :
    |(i:ℝ) - overlap (-r) r i| * r ≤ (i:ℝ)^2 := by
  by_cases hi : |i| ≤ (r:ℤ)
  · rw [overlap_symm hi, sub_self, abs_zero, zero_mul]
    exact sq_nonneg _
  have hl : |(i:ℝ) - overlap (-r) r i| ≤ |(i : ℝ)| := by
    unfold overlap
    rw [← Int.cast_sub]
    norm_cast
    simp only [abs_eq_max_neg]
    omega
  have hi' : (r:ℝ) ≤ |(i:ℝ)| := by exact_mod_cast (not_le.mp hi).le
  exact (mul_le_mul hl hi' hr.le (abs_nonneg _)).trans_eq (by rw [← sq, sq_abs])

lemma shift_add (r : ℕ) (x y : ℝ) (X : Profile ℝ) :
    shifted r y (shifted r x X) = shifted r (x+y) X := by
  funext i
  simp only [shifted, add_mul, add_assoc]

@[simp] lemma shift_zero (r : ℕ) (X : Profile ℝ) : shifted r 0 X = X := by
  funext i
  simp [shifted]

lemma shifted_meas (r : ℕ) (x : ℝ) : Measurable (shifted r x) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).add measurable_const

variable {n : Counts} {b : Bits} {s : Time} {r : ℕ}

lemma ramp_cap (hn : good n) (X : Profile ℝ) (p : ℝ) :
    height n b s 0 (shifted r p X) ≤ height n b s 0 X + |p| * r := by
  apply compare_heights hn
  intro i _
  exact add_le_add le_rfl ((le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (clamp_bound r i.2.1) (abs_nonneg p))))

lemma ramp_comp (hn : good n) (X : Profile ℝ) {p : ℝ} (hp : 0 ≤ p) :
    height n b s 0 (shifted r p X) + height n b s 0 (shifted r (-p) X) ≤
      height n b s 0 (fun i => X i + p*i) + height n b s 0 (fun i => X i + (-p)*i) := by
  obtain ⟨u,hu,eu⟩ := (full_max hn b s 0 (shifted r p X)).1
  obtain ⟨v,hv,ev⟩ := (full_max hn b s 0 (shifted r (-p) X)).1
  have hit (q : ℝ) (w : Trail) (hw : w ∈ routes n (marks b) 0 s 0) :
      X w.2.1 + q*w.2.1 + w.2.2 ≤ height n b s 0 (fun i => X i + q*i) :=
    (full_max hn b s 0 _).2 (mem_image_of_mem _ hw)
  have h := mul_le_mul_of_nonneg_left (clamp_pair r u.2.1 v.2.1) hp
  unfold Endgame.offer shifted at eu ev
  unfold shifted
  rcases le_total (v.2.1:ℝ) u.2.1 with hi | hi
  · rw [abs_of_nonneg (sub_nonneg.mpr hi)] at h
    linarith only [eu,ev,h,hit p u hu,hit (-p) v hv]
  · rw [abs_of_nonpos (sub_nonpos.mpr hi)] at h
    linarith only [eu,ev,h,hit (-p) u hu,hit p v hv]

lemma ramp_min (hn : good n) (X : Profile ℝ) (p : ℝ) :
    2 * height n b s 0 X ≤
      height n b s 0 (shifted r p X) + height n b s 0 (shifted r (-p) X) := by
  obtain ⟨u,hu,eu⟩ := (full_max hn b s 0 X).1
  have h (q : ℝ) := (full_max hn b s 0 (shifted r q X)).2 (mem_image_of_mem _ hu)
  have hl := h p
  have hr := h (-p)
  unfold Endgame.offer at eu hl hr
  unfold shifted at hl hr ⊢
  linarith only [eu,hl,hr]

end TetrominoDeposition.Endgame.Curvature
