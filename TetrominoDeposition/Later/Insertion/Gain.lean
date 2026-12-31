/-
Le Chen. L:insertion-size, fixed anchor versus ordinary last launch. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Later.Insertion.Target
import TetrominoDeposition.Ring.GainBounds
import TetrominoDeposition.Ring.Strip

public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set
open TetrominoDeposition.Graphical TetrominoDeposition.Ring

namespace TetrominoDeposition.Later.Insertion

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℕ → Letter L}

/-- Integrate over the prefix first. Even an arbitrary test on surfaces
and letters restricts to a function on a finite product. -/
private lemma next_letter (h : IID P (letterLaw L μ) Z) (m : ℕ)
    (F : Surface L → Letter L → ℝ) :
    Integrable (fun ω => F (height (Z ω) m) (Z ω m)) P ∧
      (∫ ω, F (height (Z ω) m) (Z ω m) ∂P) =
        ∫ a, ∫ ω, F (height (Z ω) m) a ∂P ∂letterLaw L μ := by
  let K := fun p : (Fin m → Letter L) × Letter L => F (run (List.ofFn p.1) 0) p.2
  have hi : IndepFun (fun ω (i : Fin m) => Z ω i.val) (fun ω => Z ω m) P :=
    (h.strip m).comp measurable_id (measurable_pi_apply 0)
  have hl := hi.hasLaw_prod (h.prefix_law m) (h.2.2 m)
  have hk : Integrable K ((wordLaw L μ m).prod (letterLaw L μ)) := Integrable.of_finite
  simp_rw [height, prefix_list]
  refine ⟨hl.integrable_comp hk, (hl.integral_comp hk.aestronglyMeasurable).trans
    ((integral_prod_symm K hk).trans ?_)⟩
  apply integral_congr_ae
  filter_upwards with a
  exact ((h.prefix_law m).integral_comp
    (measurable_of_countable (fun u : Fin m → Letter L => K (u,a))).aestronglyMeasurable).symm

omit [IsProbabilityMeasure P] in
/-- Rotate the prefix only, leaving any parameters of the test fixed. -/
private lemma rotate_prefix (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (m : ℕ) (d : ZMod L) (F : Surface L → ℝ) :
    (∫ ω, F (height (Z ω) m) ∂P) = ∫ ω, F (rotate d (height (Z ω) m)) ∂P := by
  let Y := fun ω k => moveLetter d (Z ω k)
  have mm : Measurable (moveLetter d) := measurable_of_countable _
  have hy : IID P (letterLaw L μ) Y :=
    ⟨Measurable.of_eval fun _ => mm.comp h.1.eval,
      h.2.1.comp (fun _ => moveLetter d) (fun _ => mm),
      fun k => (moveLetter_law μ d).comp (h.2.2 k)⟩
  refine (prefix_integral h m F).trans ((prefix_integral hy m F).symm.trans ?_)
  apply integral_congr_ae
  filter_upwards [h.fits_ae ha] with ω hw
  have eq := run_rotate (hw m) 0 d
  rw [List.map_map] at eq
  exact congrArg F eq

/-- The expected total gain at a prescribed anchor is the ordinary increment. -/
private lemma total_gain (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (m : ℕ) (x : ZMod L) :
    let A := fun H : Surface L => fun a : Letter L => massHeight (launch H a) - massHeight H
    Integrable (fun ω => A (height (Z ω) m) (x, (Z ω m).2)) P ∧
      (∫ ω, A (height (Z ω) m) (x, (Z ω m).2) ∂P) = increment L μ m := by
  intro A
  obtain ⟨hi, he⟩ := next_letter h m (fun H a => A H (x,a.2))
  refine ⟨hi, he.trans ?_⟩
  have hu : increment L μ m = ∫ ω, A (height (Z ω) m) (Z ω m) ∂P := by
    rw [increment_difference h h]
    simp only [A, height, List.range_succ, List.map_append, List.map_singleton, run_snoc]
  rw [hu, (next_letter h m A).2]
  apply integral_congr_ae
  apply ae_iff_of_countable.mpr
  rintro ⟨y,g⟩ hg
  have hw : Landing.width g < L := by
    apply ha.2 g
    intro hz
    exact hg (by rw [letterLaw, ← singleton_prod_singleton, Measure.prod_prod, hz, mul_zero])
  let d := y - x
  have heq : moveLetter d (y,g) = (x,g) := by simp [moveLetter,d]
  have hs (H : Surface L) : massHeight (rotate d H) = massHeight H :=
    Equiv.sum_comp (Equiv.addRight d) H
  refine (rotate_prefix ha h m d (fun H => A H (x,g))).trans ?_
  apply integral_congr_ae
  filter_upwards with ω
  dsimp only [A]
  rw [← heq, launch_rotate (a := (y,g)) hw, hs, hs]

/-- Every coordinate change is nonnegative, so the largest is at most their sum. -/
theorem size_le_total (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (m : ℕ) (x : ZMod L) :
    let J := fun ω => ‖launch (height (Z ω) m) (x, (Z ω m).2) - height (Z ω) m‖
    Integrable J P ∧ (∫ ω, J ω ∂P) ≤ 4 * (L : ℝ) := by
  intro J
  have hi : Integrable J P := (next_letter h m (fun H a => ‖launch H (x,a.2) - H‖)).1
  obtain ⟨hiA, he⟩ := total_gain ha h m x
  refine ⟨hi, le_trans (integral_mono_ae hi hiA ?_) (he.trans_le (increment_bounds ha h m).2)⟩
  filter_upwards [h.fits_ae ha] with ω hw
  have hf := hw (m+1)
  rw [List.range_succ, List.map_append, List.map_singleton] at hf
  let H := height (Z ω) m
  let a : Letter L := (x, (Z ω m).2)
  have hn (i) : 0 ≤ launch H a i - H i :=
    sub_nonneg.mpr (launch_grows (a := a) (fits_snoc hf).2 H i)
  change ‖launch H a - H‖ ≤ massHeight (launch H a) - massHeight H
  unfold massHeight
  rw [← Finset.sum_sub_distrib, pi_norm_le_iff_of_nonempty]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (hn i)]
  exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)

end TetrominoDeposition.Later.Insertion
