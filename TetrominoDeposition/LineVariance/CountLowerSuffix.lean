/-
Le Chen. T:line-variance. The fixed-suffix insertion mean and the centered conditional
Cauchy bound. Book, Chapter 12, read backwards.
-/
module

public import TetrominoDeposition.LineVariance.CountLowerPoisson
public import TetrominoDeposition.LineVariance.Suffix.Closure
public import TetrominoDeposition.LineVariance.ReverseInsertionProof
public import TetrominoDeposition.Ring.GainBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.LineVariance.CountLower

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ]

/-- Every inserted mark is allowed, including marks of zero mass. -/
private lemma anchor_integral (s : Finset (ZMod L)) (c : ℝ) :
    (∫ a, if a.1 ∈ s then c else 0 ∂letterLaw L μ) = (s.card : ℝ) / L * c := by
  let f := (s : Set (ZMod L)).indicator (fun _ => c)
  have hf : HasLaw Prod.fst (uniformOn (Set.univ : Set (ZMod L))) (letterLaw L μ) :=
    measurePreserving_fst.hasLaw
  have eq : (∫ a, if a.1 ∈ s then c else 0 ∂letterLaw L μ) =
      ∫ i, f i ∂uniformOn Set.univ := by
    simpa only [Function.comp_def, f, Set.indicator, Finset.mem_coe] using
      hf.integral_comp (measurable_of_countable f).aestronglyMeasurable
  rw [eq]
  unfold f
  rw [integral_indicator_const _ s.measurableSet, smul_eq_mul, measureReal_def,
    uniformOn_univ, Measure.count_apply_finset, ZMod.card, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

omit [NeZero L] in
/-- A path attaining the old height fixes a single anchor. At that
anchor every mark raises the input to this same path by at least one. -/
private lemma witness (hL : 9 ≤ L) (v : List (Letter L)) (h : Surface L) :
    ∃ x : ZMod L, ∀ a : Letter L,
      (if a.1 ∈ ({x} : Finset (ZMod L)) then (1 : ℝ) else 0) ≤
        run (a :: v) h 0 - run v h 0 := by
  have hv := fits hL v
  obtain ⟨p, hp, he⟩ := (paths_top hv h 0).1
  refine ⟨p.2.1, fun a => ?_⟩
  have ha := fits hL [a] a (by simp)
  have hb := (paths_top hv (launch h a) 0).2 (Set.mem_image_of_mem _ hp)
  change h p.2.1 + (p.2.2 : ℝ) = run v h ((0 : ℤ) : ZMod L) at he
  change launch h a p.2.1 + (p.2.2 : ℝ) ≤ run v (launch h a) ((0 : ℤ) : ZMod L) at hb
  rw [Int.cast_zero] at he hb
  change _ ≤ run v (launch h a) 0 - run v h 0
  split
  · rename_i hx
    have hx' := Finset.mem_singleton.mp hx
    have hr := anchor_gain ha h
    rw [hx'] at hr
    linarith only [hr, he, hb]
  · linarith only [launch_grows ha h p.2.1, he, hb]

private lemma fixed_mean (hL : 9 ≤ L) (v : List (Letter L)) (h : Surface L) :
    1 / (L : ℝ) ≤ ∫ a, run (a :: v) h 0 - run v h 0 ∂letterLaw L μ := by
  obtain ⟨x, hx⟩ := witness hL v h
  refine le_trans ?_ (integral_mono Integrable.of_finite Integrable.of_finite hx)
  rw [anchor_integral, Finset.card_singleton, Nat.cast_one, mul_one]

lemma suffix_mean (hL : 9 ≤ L) (j : ℕ) (v : List (Letter L)) :
    1 / (L : ℝ) ≤ ∫ a, insertionGain L μ j v a ∂letterLaw L μ := by
  unfold insertionGain avg
  rw [integral_integral_swap Integrable.of_finite]
  simp only [run_append]
  refine le_trans ?_ (integral_mono (integrable_const _) Integrable.of_finite
    (fun u => fixed_mean μ hL v (run (List.ofFn u) 0)))
  rw [integral_const, probReal_univ, one_smul]

omit [IsProbabilityMeasure μ] in
private lemma outside (hL : 9 ≤ L) (j : ℕ) (v : List (Letter L)) (a : Letter L)
    (ha : a.1 ∉ suffixAnchors v) : insertionGain L μ j v a = 0 := by
  have ho := ((suffixLocalization L hL).1 v).2.1 a ha
  simp only [insertionGain, avg, run_append, ho, sub_self, integral_zero]

/-- Cauchy on the support by completing the square with a constant c.
Outside the anchor set both terms in the pointwise minorant vanish. -/
private lemma cauchy (s : Finset (ZMod L)) (hs : 1 ≤ s.card) (d : Letter L → ℝ)
    (hz : ∀ a : Letter L, a.1 ∉ s → d a = 0) :
    ((L : ℝ) / s.card - 1) * (∫ a, d a ∂letterLaw L μ) ^ 2 ≤ variance d (letterLaw L μ) := by
  let m := ∫ a, d a ∂letterLaw L μ
  let c := (L : ℝ) / s.card * m
  have h (a : Letter L) : 2 * c * d a - (if a.1 ∈ s then c ^ 2 else 0) ≤ d a ^ 2 := by
    split
    · linarith only [sq_nonneg (d a - c)]
    · rename_i ha
      simp [hz a ha]
  have hi := integral_mono (μ := letterLaw L μ) Integrable.of_finite Integrable.of_finite h
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    anchor_integral] at hi
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hM : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs
  rw [ReverseWord.finite_variance]
  refine le_trans ?_ (sub_le_sub hi le_rfl)
  unfold c m
  apply le_of_eq
  field_simp
  ring

lemma suffix : SuffixVarianceLower := by
  intro L _ hL μ _ j v d M m
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨h₁, h₂, _⟩ := ((suffixLocalization L hL).1 v).2.2
  have hm : 1 / (L : ℝ) ≤ m := suffix_mean μ hL j v
  have hz := outside μ hL j v
  have hc := cauchy μ (suffixAnchors v) h₁ d hz
  refine ⟨hm, hz, hc, le_trans ?_ hc⟩
  have hM : 0 < M := Nat.cast_pos.mpr h₁
  have hML : M ≤ L := Nat.cast_le.mpr h₂
  have hpos := sub_nonneg.mpr ((one_le_div₀ hM).mpr hML)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) hpos)
  apply le_of_eq
  change 1 / ((L : ℝ) * M) - 1 / (L : ℝ) ^ 2 = ((L : ℝ) / M - 1) * (1 / (L : ℝ)) ^ 2
  field_simp

end TetrominoDeposition.LineVariance.CountLower
