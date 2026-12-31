/-
Le Chen. T:line-variance. Mean length of the backward interval and
mean number of candidate anchor residues for a finite IID suffix.
-/
module

public import TetrominoDeposition.LineVariance.Suffix.Geometry
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

namespace Suffix

variable {L : ℕ}

/-- Extra sites added at the old end e by the next letter read backwards. -/
def extension (e : ℤ) (a : Letter L) : ℝ :=
  if a.1 ∈ anchorBand L e e then 4 else 0

lemma length_cons (a : Letter L) (v : List (Letter L)) :
    (inputLength (a :: v) : ℝ) = inputLength v +
      extension (suffixInterval v).1 a + extension (suffixInterval v).2 a := by
  obtain ⟨hl, hb⟩ := contains_zero v
  have he : inputLength (a :: v) = inputLength v +
      (if a.1 ∈ anchorBand L (suffixInterval v).1 (suffixInterval v).1 then 4 else 0) +
      (if a.1 ∈ anchorBand L (suffixInterval v).2 (suffixInterval v).2 then 4 else 0) := by
    simp only [inputLength, interval_cons, Int.card_Icc]
    split_ifs <;> omega
  rw [he]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero, extension]

variable [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ]

/-- Four possible anchor lifts, each of mass at most 1/L after projecting
to residues. The mark is integrated out with its entire probability law. -/
lemma mean_extension (e : ℤ) :
    (∫ a, extension e a ∂letterLaw L μ) ≤ 16 / (L : ℝ) := by
  let s := anchorBand L e e
  have hs : s.card ≤ 4 := by
    unfold s anchorBand
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  let f := (s : Set (ZMod L)).indicator (fun _ => (4 : ℝ))
  have hf : HasLaw Prod.fst (uniformOn (Set.univ : Set (ZMod L))) (letterLaw L μ) :=
    measurePreserving_fst.hasLaw
  have eq : (∫ a, extension e a ∂letterLaw L μ) = ∫ i, f i ∂uniformOn Set.univ := by
    simpa only [Function.comp_def, f, Set.indicator, Finset.mem_coe, s, extension] using
      hf.integral_comp (measurable_of_countable f).aestronglyMeasurable
  rw [eq]
  unfold f
  rw [integral_indicator_const _ s.measurableSet, smul_eq_mul, measureReal_def,
    uniformOn_univ, Measure.count_apply_finset, ZMod.card, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show s.card * 4 ≤ 16 by omega)

/-- No disjointness between the two end tests is needed. -/
lemma mean_step (v : List (Letter L)) :
    (∫ a, (inputLength (a :: v) : ℝ) ∂letterLaw L μ) ≤
      inputLength v + 32 / (L : ℝ) := by
  simp_rw [length_cons]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_const, probReal_univ, one_smul]
  refine (add_le_add (add_le_add le_rfl (mean_extension μ _)) (mean_extension μ _)).trans_eq ?_
  ring

/-- Split the finite product at coordinate zero and integrate the first
chronological letter with the remaining k letters fixed. -/
lemma avg_cons (k : ℕ) (f : List (Letter L) → ℝ) :
    avg L μ (k + 1) f = avg L μ k (fun v => ∫ a, f (a :: v) ∂letterLaw L μ) := by
  let F := fun p : Letter L × (Fin k → Letter L) => f (p.1 :: List.ofFn p.2)
  have h : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Letter L) 0)
      (wordLaw L μ (k + 1)) ((letterLaw L μ).prod (wordLaw L μ k)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => letterLaw L μ) 0
  have hi : Integrable F ((letterLaw L μ).prod (wordLaw L μ k)) := Integrable.of_finite
  have tail (u : Fin (k + 1) → Letter L) :
      Fin.removeNth 0 u = fun i : Fin k => u i.succ := by
    funext i
    exact congrArg u (Fin.zero_succAbove i)
  simpa only [avg, List.ofFn_succ, F, MeasurableEquiv.piFinSuccAbove_apply,
    Fin.insertNthEquiv_symm_apply, tail] using
    (h.integral_comp' F).trans (integral_prod_symm F hi)

lemma avg_le_add (k : ℕ) (f g : List (Letter L) → ℝ) (c : ℝ)
    (hfg : ∀ v, f v ≤ g v + c) :
    avg L μ k f ≤ avg L μ k g + c := by
  unfold avg
  calc
    _ ≤ ∫ u, g (List.ofFn u) + c ∂wordLaw L μ k :=
      integral_mono Integrable.of_finite Integrable.of_finite fun u => hfg (List.ofFn u)
    _ = _ := by rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_const, probReal_univ, one_smul]

lemma mean_length (k : ℕ) :
    avg L μ k (fun v => (inputLength v : ℝ)) ≤ 1 + 32 * (k : ℝ) / (L : ℝ) := by
  induction k with
  | zero => simp [avg, inputLength, suffixInterval]
  | succ k ih =>
    rw [avg_cons]
    refine (avg_le_add μ k _ (fun v => (inputLength v : ℝ)) _ (mean_step μ)).trans ?_
    refine (add_le_add_left ih _).trans_eq ?_
    rw [Nat.cast_succ]
    ring

lemma mean_anchors (k : ℕ) :
    avg L μ k (fun v => ((suffixAnchors v).card : ℝ)) ≤ 4 + 32 * (k : ℝ) / (L : ℝ) := by
  refine (avg_le_add μ k _ (fun v => (inputLength v : ℝ)) 3 ?_).trans ?_
  · intro v
    exact_mod_cast (card_bounds v).2.2
  · refine (add_le_add_left (mean_length μ k) _).trans_eq ?_
    ring

end Suffix

/-- A1 for T:line-variance. Localization and mean size at fixed suffix count. -/
theorem suffixLocalization : SuffixLocalization := by
  intro L _ hL
  refine ⟨fun v => ⟨Suffix.path_input v, Suffix.outside hL v, Suffix.card_bounds v⟩, ?_⟩
  intro μ _ k
  exact ⟨Suffix.mean_length μ k, Suffix.mean_anchors μ k⟩

end TetrominoDeposition.LineVariance
