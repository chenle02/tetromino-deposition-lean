/-
Le Chen. The fixed-count variational speed and its finite witnesses. Book, Chapter 4.
-/
module

public import TetrominoDeposition.Ring.SpeedTarget
public import TetrominoDeposition.Ring.Blocks
public import TetrominoDeposition.Ring.Observe
public import TetrominoDeposition.Ring.Walk

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring

open Graphical

instance letter_probability (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (letterLaw L μ) := by
  unfold letterLaw
  infer_instance

variable {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Mark} {Z : Ω → ℕ → Letter L}

/-- Every observable restricts to a function on a finite word space. -/
lemma prefix_integral (h : IID P (letterLaw L μ) Z) (n : ℕ) (f : Surface L → ℝ) :
    (∫ ω, f (height (Z ω) n) ∂P) =
      ∫ u, f (run (List.ofFn u) 0) ∂wordLaw L μ n := by
  simp_rw [height, prefix_list]
  exact (h.prefix_law n).integral_comp
    (measurable_of_countable (fun u : Fin n → Letter L => f (run (List.ofFn u) 0))).aestronglyMeasurable

variable [IsProbabilityMeasure μ]

lemma prefix_integrable (h : IID P (letterLaw L μ) Z) (n : ℕ) (f : Surface L → ℝ) :
    Integrable (fun ω => f (height (Z ω) n)) P := by
  have hi : Integrable (fun u => f (run (List.ofFn u) 0)) (wordLaw L μ n) :=
    Integrable.of_finite
  simp_rw [height, prefix_list]
  exact (h.prefix_law n).integrable_comp hi

variable [IsProbabilityMeasure P]

lemma column_expectation (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (n : ℕ) (x : ZMod L) :
    (∫ ω, height (Z ω) n x ∂P) = expectedHeight L μ n := by
  have hr := (statistics_fixed (wordDynamics ha.1) ha h n).2.1 x
  have hd : IdentDistrib (fun ω => height (Z ω) n x) (fun ω => height (Z ω) n 0) P P := by
    simpa only [comp_def, rotate, zero_add] using
      hr.comp (u := fun H : Surface L => H 0) (measurable_pi_apply _)
  exact hd.integral_eq.trans (prefix_integral h n (fun H => H 0))

lemma expectedHeight_bounds (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (n : ℕ) :
    0 ≤ expectedHeight L μ n ∧ expectedHeight L μ n ≤ 4 * (n : ℝ) := by
  rw [← column_expectation ha h n 0]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [h.fits_ae ha] with ω hw
    exact run_grows (hw n) 0 0
  · refine (integral_mono_ae (prefix_integrable h n (fun H => H 0))
      (integrable_const (4 * (n : ℝ))) ?_).trans_eq ?_
    · filter_upwards [h.fits_ae ha] with ω hw
      simpa only [height, List.length_map, List.length_range] using run_bound (hw n) 0
    · rw [integral_const, probReal_univ, one_smul]

/-- The supremum uses only positive counts. The upper bound includes zero. -/
theorem unit_speed (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) :
    0 ≤ launchSpeed L μ ∧
    (∀ n x, (∫ ω, height (Z ω) n x ∂P) ≤ launchSpeed L μ * n) ∧
    ∀ b : ℝ, b < launchSpeed L μ → ∀ x, ∃ n : ℕ, 0 < n ∧
      b * n < ∫ ω, height (Z ω) n x ∂P := by
  let r := fun m : ℕ => expectedHeight L μ (m+1) / ((m+1 : ℕ) : ℝ)
  have hp (m : ℕ) : (0 : ℝ) < ((m+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hb : BddAbove (range r) := by
    refine ⟨4,?_⟩
    rintro _ ⟨m,rfl⟩
    exact (div_le_iff₀ (hp m)).mpr (expectedHeight_bounds ha h (m+1)).2
  have hr (m : ℕ) : r m ≤ launchSpeed L μ := le_csSup hb (mem_range_self m)
  refine ⟨(div_nonneg (expectedHeight_bounds ha h 1).1 (hp 0).le).trans (hr 0),?_,?_⟩
  · intro n x
    cases n with
    | zero => simp [height, run]
    | succ m =>
      rw [column_expectation ha h]
      exact (div_le_iff₀ (hp m)).mp (hr m)
  · intro b hlt x
    obtain ⟨_,⟨m,rfl⟩,hm⟩ := exists_lt_of_lt_csSup (range_nonempty r) hlt
    refine ⟨m+1,Nat.succ_pos _,?_⟩
    rw [column_expectation ha h]
    exact (lt_div_iff₀ (hp m)).mp hm

end TetrominoDeposition.Ring
