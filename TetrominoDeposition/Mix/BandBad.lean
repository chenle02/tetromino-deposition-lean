/-
Le Chen. Proof of L:exit-band, eighth part: the short step from s to s+d.
The clocks and the noise satisfy the input of the model, and off an event of small probability
the true height is close to the model.
-/
module

public import TetrominoDeposition.Mix.BandError
public import TetrominoDeposition.Mix.BandPast
public import TetrominoDeposition.Mix.BandRing
public import TetrominoDeposition.Mix.BandNoise
public import TetrominoDeposition.Mix.BandMoment

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Profile good delta)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {v r : ℝ}

/-- One if the site rings during (s,t]. -/
def rang (N : Ω → Counts) (x : ℤ) (s t : Time) (ω : Ω) : ℝ :=
  if N ω x t = N ω x s then 0 else 1

def noiseStep (W : Ω → Noise) (x : ℤ) (s t : Time) (ω : Ω) : ℝ := W ω x t - W ω x s

omit [IsProbabilityMeasure P] in
lemma rang_meas (h : StickyNoise P N W) (x : ℤ) (s t : Time) : Measurable (rang N x s t) :=
  Measurable.ite (measurableSet_eq_fun h.clocks.1.eval.eval h.clocks.1.eval.eval)
    measurable_const measurable_const

omit [IsProbabilityMeasure P] in
lemma noiseStep_meas (h : StickyNoise P N W) (x : ℤ) (s t : Time) :
    Measurable (noiseStep W x s t) := h.measurable.eval.eval.sub h.measurable.eval.eval

omit [IsProbabilityMeasure P] in
/-- The mean of `rang`. -/
lemma rang_mean (h : StickyNoise P N W) (x : ℤ) (s d : Time) :
    (∫ ω, rang N x s (s + d) ω ∂P) = 1 - Real.exp (-(d : ℝ)) := by
  have hl := h.clocks.2.2.2.2 x s (s + d) le_self_add
  rw [add_tsub_cancel_left] at hl
  have h1 : (∫ ω, rang N x s (s + d) ω ∂P) =
      ∫ ω, ({k : ℕ | k ≠ 0}.indicator (fun _ => (1 : ℝ))) (N ω x (s+d) - N ω x s) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [h.clocks.2.1] with ω hω
    have hm := (hω x).2.1 (le_self_add : s ≤ s + d)
    by_cases he : N ω x (s+d) = N ω x s
    · simp [rang, he]
    · have : N ω x (s+d) - N ω x s ≠ 0 := by omega
      simp [rang, he, this]
  rw [h1]
  refine (hl.integral_comp (f := {k : ℕ | k ≠ 0}.indicator fun _ => (1 : ℝ))
    (measurable_of_countable _).aestronglyMeasurable).trans ?_
  refine (integral_indicator_one (to_countable _).measurableSet).trans ?_
  have hc : {k : ℕ | k ≠ 0} = {0}ᶜ := by ext; simp
  rw [hc, probReal_compl_eq_one_sub (measurableSet_singleton _)]
  simp [measureReal_def, poissonMeasure_singleton, (Real.exp_pos _).le]

/-- The step satisfies the input of the model. -/
theorem step_input (h : CentredNoise v P N W) (x : ℤ) (s d : Time)
    (L2 : ∀ y, MemLp (flat r N W y s) 2 P) :
    StepInput P (flat r N W x s) (flat r N W (x-1) s) (flat r N W (x+1) s)
      (rang N x s (s+d)) (noiseStep W x s (s+d)) (1 - Real.exp (-(d : ℝ))) (v * d) where
  mh := flat_meas h.toStickyNoise r _ _
  ma := flat_meas h.toStickyNoise r _ _
  mb := flat_meas h.toStickyNoise r _ _
  mJ := rang_meas h.toStickyNoise _ _ _
  mD := noiseStep_meas h.toStickyNoise _ _ _
  Lh := L2 _
  La := L2 _
  Lb := L2 _
  LD := h.square x s (s+d) le_self_add
  bit ω := by unfold rang; split_ifs <;> simp
  past := by
    have hi := past_future h.toStickyNoise r (fun _ => 0) (le_self_add : s ≤ s + d)
    have m1 : Measurable fun V : ℤ → ℝ => (V x, V (x-1), V (x+1)) := by fun_prop
    have m2 : Measurable fun U : ℤ × Bool → ℝ =>
        ((if U (x, true) = 0 then 0 else 1 : ℝ), U (x, false)) :=
      (Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop))
        measurable_const measurable_const).prodMk (by fun_prop)
    have := hi.comp m1 m2
    refine this.congr (ae_of_all _ fun ω => rfl) (ae_of_all _ fun ω => ?_)
    simp [joint, rang, noiseStep, sub_eq_zero]
  apart := by
    have m1 : Measurable fun n : Counts => (if n x (s+d) = n x s then 0 else 1 : ℝ) :=
      Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop))
        measurable_const measurable_const
    have m2 : Measurable fun w : Noise => w x (s+d) - w x s := by fun_prop
    exact h.indep.comp m1 m2
  ring := rang_mean h.toStickyNoise x s d
  mean := h.mean x s (s+d) le_self_add
  square := by
    have := h.second x s (s+d) le_self_add
    simpa [noiseStep] using this

/-- The event on which the model may fail: two rings near x, or a ring at x and one of the
three noises moving by more than e. -/
theorem bad_event (h : CentredNoise v P N W) (x : ℤ) (s d : Time) (e m : ℝ)
    (hQ : ∀ y, ∃ Q : Set Noise, MeasurableSet Q ∧
      (∀ᵐ ω ∂P, ω ∈ moved W s (s+d) e y → W ω ∈ Q) ∧ P.real (W ⁻¹' Q) ≤ m) :
    ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ 3 * (d : ℝ) ^ 2 + 3 * d * m ∧
      ∀ᵐ ω ∂P, ω ∉ B → |flat r N W x (s+d) ω -
        model r (flat r N W x s) (flat r N W (x-1) s) (flat r N W (x+1) s)
          (rang N x s (s+d)) (noiseStep W x s (s+d)) ω| ≤ 4 * e * rang N x s (s+d) ω := by
  choose Q mQ cQ pQ using hQ
  let R : ℤ → Set Ω := fun y => {ω | delta N y s (s+d) ω ≠ 0}
  let T : Set Ω := {ω | 2 ≤ delta N x s (s+d) ω}
  let M : ℤ → Set Ω := fun y => R x ∩ W ⁻¹' Q y
  have dm (y : ℤ) := Graphical.delta_meas h.clocks y s (s+d)
  have mR (y : ℤ) : MeasurableSet (R y) := (dm y) (to_countable {k : ℕ | k ≠ 0}).measurableSet
  have mT : MeasurableSet T := (dm x) (to_countable {k : ℕ | 2 ≤ k}).measurableSet
  have mM (y : ℤ) : MeasurableSet (M y) := (mR x).inter (h.measurable (mQ y))
  have pT : P.real T ≤ (d : ℝ) ^ 2 := by
    have := (h.clocks.2.2.2.2 x s (s+d) le_self_add).measureReal_eq
      (p := fun k => 2 ≤ k) (to_countable _).measurableSet
    rw [add_tsub_cancel_left] at this
    exact this.le.trans (CountingPath.two_bound d)
  have pM (y : ℤ) : P.real (M y) ≤ d * m := by
    have hd : Measurable fun n : Counts => n x (s+d) - n x s := by fun_prop
    have eq := h.indep.measure_inter_preimage_eq_mul
      ((fun n : Counts => n x (s+d) - n x s) ⁻¹' {k | k ≠ 0}) (Q y)
      (hd (to_countable _).measurableSet) (mQ y)
    have : P.real (M y) = P.real (R x) * P.real (W ⁻¹' Q y) := by
      simp only [measureReal_def, ← ENNReal.toReal_mul]
      exact congrArg ENNReal.toReal eq
    rw [this]
    exact mul_le_mul (Graphical.delta_nonzero h.clocks x s d) (pQ y) measureReal_nonneg d.coe_nonneg
  refine ⟨T ∪ (R x ∩ R (x-1)) ∪ (R x ∩ R (x+1)) ∪ M x ∪ M (x-1) ∪ M (x+1),
    ((((mT.union ((mR _).inter (mR _))).union ((mR _).inter (mR _))).union (mM _)).union
      (mM _)).union (mM _), ?_, ?_⟩
  · have p1 := Graphical.delta_pair h.clocks (a := x) (b := x-1) (by omega) s d
    have p2 := Graphical.delta_pair h.clocks (a := x) (b := x+1) (by omega) s d
    have u1 := measureReal_union_le (μ := P)
      (T ∪ (R x ∩ R (x-1)) ∪ (R x ∩ R (x+1)) ∪ M x ∪ M (x-1)) (M (x+1))
    have u2 := measureReal_union_le (μ := P)
      (T ∪ (R x ∩ R (x-1)) ∪ (R x ∩ R (x+1)) ∪ M x) (M (x-1))
    have u3 := measureReal_union_le (μ := P) (T ∪ (R x ∩ R (x-1)) ∪ (R x ∩ R (x+1))) (M x)
    have u4 := measureReal_union_le (μ := P) (T ∪ (R x ∩ R (x-1))) (R x ∩ R (x+1))
    have u5 := measureReal_union_le (μ := P) T (R x ∩ R (x-1))
    change P.real (R x ∩ R (x-1)) ≤ _ at p1
    change P.real (R x ∩ R (x+1)) ≤ _ at p2
    linarith [pM x, pM (x-1), pM (x+1)]
  · filter_upwards [(Graphical.depth_and_good h.clocks).2, h.cadlag, h.clocks.2.1,
      cQ x, cQ (x-1), cQ (x+1)] with ω hn hw hc c0 cl cr hB
    have path := flow_path hn hw r (fun _ => 0)
    have mono (y : ℤ) := (hc y).2.1 (le_self_add : s ≤ s + d)
    by_cases he : N ω x (s+d) = N ω x s
    · have := (path x).2.2.1 s (s+d) le_self_add he.symm
      have : flat r N W x (s+d) ω = flat r N W x s ω + noiseStep W x s (s+d) ω := by
        simp only [flat, noiseStep]; linarith
      rw [this]
      simp [model, rang, he]
    · have hR : ω ∈ R x := by
        change N ω x (s+d) - N ω x s ≠ 0
        have := mono x; omega
      simp only [mem_union, not_or] at hB
      obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := hB
      have one : N ω x (s+d) = N ω x s + 1 := by
        have : ¬ 2 ≤ N ω x (s+d) - N ω x s := b1
        have := mono x; omega
      have quiet (y : ℤ) (hy : ω ∉ R x ∩ R y) : N ω y (s+d) = N ω y s := by
        have : ¬ (N ω y (s+d) - N ω y s ≠ 0) := fun q => hy ⟨hR, q⟩
        have := mono y; omega
      have still (y : ℤ) (c : ω ∈ moved W s (s+d) e y → W ω ∈ Q y) (hy : ω ∉ M y) :
          ∀ u ∈ Icc s (s+d), |W ω y (s+d) - W ω y u| ≤ e := by
        intro u hu
        by_contra hlt
        exact hy ⟨hR, c ⟨u, hu, not_le.1 hlt⟩⟩
      have key := one_ring hn.1 path (le_self_add : s ≤ s + d) one (quiet _ b2) (quiet _ b3)
        (still _ c0 b4) (still _ cl b5) (still _ cr b6)
      have hJ : rang N x s (s+d) ω = 1 := by simp [rang, he]
      have hG : model r (flat r N W x s) (flat r N W (x-1) s) (flat r N W (x+1) s)
          (rang N x s (s+d)) (noiseStep W x s (s+d)) ω =
          ringValue r (noiseFlow r (N ω, W ω, fun _ => 0)) x s + (W ω x (s+d) - W ω x s) := by
        simp only [model, hJ, ringed, ringValue, flat, noiseStep]; ring
      rw [hG, hJ, mul_one]
      exact key

end TetrominoDeposition.Mix
