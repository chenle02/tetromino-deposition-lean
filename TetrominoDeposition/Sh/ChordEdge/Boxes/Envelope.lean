/-
Le Chen. P:sh-chord B1. Uniform 80th moments over a bounded time interval. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Events
public import TetrominoDeposition.Cell.LegBound
public import TetrominoDeposition.Cell.VelocityClosure
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time}

abbrev sites (r : ℝ) := Finset.Icc (-(⌊r⌋₊ : ℤ)) (⌊r⌋₊ : ℤ)

lemma zero_site (r : ℝ) : (0 : ℤ) ∈ sites r := by simp [sites]

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma le_X {y : ℤ} (hy : y ∈ sites r) (ω : Ω) :
    max (chordScore μ N B r 0 y ω - r * v) 0 ≤ X μ N B v r ω :=
  le_ciSup (f := fun z : sites r => max (chordScore μ N B r 0 z ω - r * v) 0)
    (Set.finite_range _).bddAbove (⟨y, hy⟩ : sites r)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
lemma X_nonneg (ω : Ω) : 0 ≤ X μ N B v r ω :=
  (le_max_right _ _).trans (le_X (zero_site r) ω)

omit [IsProbabilityMeasure μ] in
lemma depth_mem (h : Inputs μ P N B) (z : ℤ) (t : Time) :
    MemLp (fun ω => (scoreDepth (N ω) z (initialWindow t) .output : ℝ)) 80 P := by
  let G (ω : Ω) := (scoreDepth (N ω) z (initialWindow t) .output : ℝ)
  have he : integrableExpSet G P = univ :=
    eq_univ_of_forall fun u => ((full_depth h.1 z (initialWindow t) .output).2.2.2.2 u).1
  have hi : 0 ∈ interior (integrableExpSet G P) := by simp [he]
  simpa using memLp_of_mem_interior_integrableExpSet hi 80

omit [IsProbabilityMeasure μ] in
/-- At the horizon use the full search at every possible output.
Monotonicity in duration controls the score at earlier times. -/
lemma pair_envelope (hμ : 0 < chordClock μ) (h : Inputs μ P N B) (T v : ℝ) :
    ∃ H : Ω → ℝ, MemLp H 80 P ∧ ∀ r ∈ Icc 1 T,
      (∀ᵐ ω ∂P, ‖X μ N B v r ω‖ ≤ H ω) ∧ (∀ᵐ ω ∂P, ‖Y μ N B v r ω‖ ≤ H ω) := by
  let t := chordTime μ T
  let G (z : ℤ) (ω : Ω) := (scoreDepth (N ω) z (initialWindow t) .output : ℝ)
  let S (ω : Ω) := ∑ z ∈ sites T, G z ω
  have hm : MemLp S 80 P := memLp_finsetSum (sites T) (f := G) fun z _ => depth_mem h z t
  refine ⟨fun ω => 4 * S ω + T * |v|, (hm.const_mul 4).add (memLp_const _), ?_⟩
  rintro r ⟨hr,hT⟩
  have ht : chordTime μ r ≤ t := Real.toNNReal_mono (div_le_div_of_nonneg_right hT hμ.le)
  have hr0 : 0 ≤ r := by linarith
  have hT0 := hr0.trans hT
  have hrv : |r * v| ≤ T * |v| := by
    rw [abs_mul,abs_of_nonneg hr0]; gcongr
  have hs : ∀ ω, 0 ≤ S ω := fun ω => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  constructor
  · filter_upwards [search_event h.1] with ω hω
    rw [Real.norm_of_nonneg (X_nonneg _)]
    have : Nonempty (sites r) := ⟨⟨0,zero_site r⟩⟩
    apply ciSup_le
    intro y
    have hy : y.val ∈ sites T := by
      have hle : (⌊r⌋₊ : ℤ) ≤ ⌊T⌋₊ := by exact_mod_cast Nat.floor_mono hT
      obtain ⟨a,b⟩ := Finset.mem_Icc.mp y.property
      exact Finset.mem_Icc.mpr ⟨(neg_le_neg hle).trans a,b.trans hle⟩
    have hG : G y ω ≤ S ω :=
      Finset.single_le_sum (f := fun z => G z ω) (fun _ _ => Nat.cast_nonneg _) hy
    have ha : chordScore μ N B r 0 y ω ≤ 4 * (1 + |(0:ℝ)|) * G y ω :=
      (score_time_mono hω.1 hω.2 (B ω) .output y 0 ht).trans (score_bound hω.1 hω.2)
    rw [abs_zero] at ha
    exact max_le (by linarith [(abs_le.mp hrv).1]) (by have := hs ω; positivity)
  · filter_upwards [search_event h.1] with ω hω
    rw [Real.norm_of_nonneg (show 0 ≤ Y μ N B v r ω from le_max_right _ _)]
    have ha : 0 ≤ chordScore μ N B r 0 0 ω := lineScore_nonneg hω.1 hω.2
    have := hs ω
    exact max_le (by linarith [(abs_le.mp hrv).2]) (by positivity)

omit [IsProbabilityMeasure μ] in
lemma pair_bound (hμ : 0 < chordClock μ) (h : Inputs μ P N B) (T v : ℝ) :
    BddAbove (sizeAt μ P N B v '' Icc 1 T) ∧
    ∀ r ∈ Icc 1 T, MemLp (X μ N B v r) 80 P ∧ MemLp (Y μ N B v r) 80 P := by
  obtain ⟨H,hH,hb⟩ := pair_envelope hμ h T v
  have hm (r : ℝ) : AEMeasurable (X μ N B v r) P ∧ AEMeasurable (Y μ N B v r) P := by
    have he (y : ℤ) : AEMeasurable (chordScore μ N B r 0 y) P :=
      lineScore_ae h _ _ _ _
    exact ⟨.iSup fun i => ((he i).sub aemeasurable_const).max aemeasurable_const,
      (aemeasurable_const.sub (he 0)).max aemeasurable_const⟩
  constructor
  · refine ⟨lpNorm H 80 P, ?_⟩
    rintro _ ⟨r,hr,rfl⟩
    have hs : pairNorm μ P N B v r ≤ lpNorm H 80 P := by
      apply max_le
      · exact ENNReal.toReal_mono hH.eLpNorm_ne_top
          (eLpNorm_mono_ae_real (hm r).1.aestronglyMeasurable (hb r hr).1)
      · exact ENNReal.toReal_mono hH.eLpNorm_ne_top
          (eLpNorm_mono_ae_real (hm r).2.aestronglyMeasurable (hb r hr).2)
    exact (mul_le_of_le_one_left (le_max_of_le_left ENNReal.toReal_nonneg)
      (Real.rpow_le_one_of_one_le_of_nonpos hr.1 (by norm_num))).trans hs
  · exact fun r hr => ⟨hH.mono' (hm r).1.aestronglyMeasurable (hb r hr).1,
      hH.mono' (hm r).2.aestronglyMeasurable (hb r hr).2⟩

end TetrominoDeposition.Sh.ChordEdge.Boxes
