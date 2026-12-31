/-
Le Chen. T:goe-flat, step 2: the actual rewards at finitely many points converge in
law to the field at these points. A field is determined by its laws at finitely many points.
Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.CandidateTarget
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TetrominoDeposition.Shells.LineInput.Closure
import TetrominoDeposition.Goe.CandidateExtract
import TetrominoDeposition.Goe.CompactRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe

open Shells (before)

/-! ### Rewards at finitely many points -/

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {α : unitInterval} {N : T → ℤ → ℝ≥0 → ℕ} {A : T → ℤ × ℕ → Bool}
  {c : ℝ} {n : ℕ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

/-- Every reward is measurable up to a null set. -/
lemma reward_aemeasurable (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A) (s t : ℝ) (i j : ℤ) :
    AEMeasurable (fun w => cutReward (wholeAxis N A w) s t i j) (μ.prod μ) := by
  refine ⟨_, (pairReader_meas (before (-t)) (before (-s)) j i).comp (axis_meas hm), ?_⟩
  filter_upwards [Shells.lineInput.2.2 α hα T μ N A hm] with w h
  exact (pairReader_eq h.1 h.2 s t i j).symm

lemma rescaled_aemeasurable (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A) (c n s t : ℝ)
    (i j : ℤ) :
    AEMeasurable (fun w => rescaledReward (wholeAxis N A w) c n s t i j) (μ.prod μ) :=
  ((reward_aemeasurable hα hm _ _ i j).sub_const _).div_const _

/-- Near finitely many points with s < t there is one box. -/
lemma box_around {ι : Type*} [Finite ι] {q : ι → Fin 4 → ℝ} (hq : ∀ i, q i 0 < q i 2) :
    ∃ M η δ : ℝ, 1 ≤ M ∧ 0 < η ∧ η ≤ 1 ∧ 0 < δ ∧
      ∀ i, ∀ z : Fin 4 → ℝ, (∀ a, |z a - q i a| ≤ δ) → z ∈ spaceTimeBox M η := by
  cases nonempty_fintype ι
  obtain ⟨M, hM⟩ := (Set.finite_range fun p : ι × Fin 4 => |q p.1 p.2|).bddAbove
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ q i 2 - q i 0 := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => q i 2 - q i 0
      exact ⟨_, sub_pos.2 (hq i), hi⟩
  refine ⟨max M 0 + 1, min 1 (d / 2), min 1 (d / 4), by linarith [le_max_right M 0],
    lt_min one_pos (half_pos hd0), min_le_left _ _, lt_min one_pos (by positivity),
    fun i z hz => ⟨fun a => ?_, ?_⟩⟩
  · have h1 : |q i a| ≤ M := hM ⟨(i, a), rfl⟩
    have h2 := (hz a).trans (min_le_left _ _)
    have h3 := abs_add_le (z a - q i a) (q i a)
    rw [sub_add_cancel] at h3
    linarith [le_max_left M 0]
  · have h2 := abs_le.1 ((hz 2).trans (min_le_right _ _))
    have h0 := abs_le.1 ((hz 0).trans (min_le_right _ _))
    refine (min_le_right _ _).trans ?_
    linarith [hd i, h2.1, h0.2]

/-- **The rewards converge at finitely many points.** The cuts are real and fixed, and the sites
converge after scaling. -/
theorem rewards_limit (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A)
    (H : LatticeLimit μ N A c n P K) {ι : Type*} [Fintype ι] {s t x y : ι → ℝ}
    (hst : ∀ i, s i < t i) {a b : ℕ → ι → ℤ}
    (ha : ∀ i, Tendsto (fun m => (a m i : ℝ) / n m ^ (2 / 3 : ℝ)) atTop (𝓝 (x i)))
    (hb : ∀ i, Tendsto (fun m => (b m i : ℝ) / n m ^ (2 / 3 : ℝ)) atTop (𝓝 (y i))) :
    TendstoInDistribution
      (fun m w i => rescaledReward (wholeAxis N A w) c (n m) (s i) (t i) (a m i) (b m i)) atTop
      (fun ω i => K ω (s i) (x i) (t i) (y i)) (fun _ => μ.prod μ) P := by
  let q (i : ι) : Fin 4 → ℝ := ![s i, x i, t i, y i]
  obtain ⟨M, η, δ, hM, h0, h1, hδ, box⟩ := box_around (q := q) hst
  obtain ⟨I, L, hI, hL, lim⟩ := H.boxes M η hM h0 h1
  -- the box around a point
  let r (i : ι) (z : Fin 4 → ℝ) : Fin 4 → ℝ := fun e => max (q i e - δ) (min (q i e + δ) (z e))
  have rm (i : ι) (z : Fin 4 → ℝ) : r i z ∈ spaceTimeBox M η := by
    refine box i _ fun e => abs_le.2 ⟨?_, ?_⟩
    · linarith [le_max_left (q i e - δ) (min (q i e + δ) (z e))]
    · have : r i z e ≤ q i e + δ := max_le (by linarith) (min_le_left _ _)
      linarith
  have rc (i : ι) : Continuous (r i) := continuous_pi fun e =>
    continuous_const.max (continuous_const.min (continuous_apply e))
  have rid (i : ι) {z : Fin 4 → ℝ} (h : ∀ e, |z e - q i e| ≤ δ) : r i z = z := by
    funext e
    have := abs_le.1 (h e)
    change max _ (min _ _) = _
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  let g (p : C(spaceTimeBox M η, ℝ) × (ι → Fin 4 → ℝ)) (i : ι) : ℝ := p.1 ⟨r i (p.2 i), rm i _⟩
  have gc : Continuous g := continuous_pi fun i => continuous_fst.eval
    (((rc i).comp ((continuous_apply i).comp continuous_snd)).subtype_mk _)
  -- the scaled lattice points
  let z (m : ℕ) (i : ι) : Fin 4 → ℝ := latticePoint (n m) (s i) (t i) (a m i) (b m i)
  have hz : Tendsto z atTop (𝓝 q) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun e => ?_
    fin_cases e
    · exact tendsto_const_nhds
    · exact ha i
    · exact tendsto_const_nhds
    · exact hb i
  have near : ∀ᶠ m in atTop, ∀ i e, |z m i e - q i e| ≤ δ := by
    refine eventually_all.2 fun i => eventually_all.2 fun e => ?_
    have := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hz i) e)
    filter_upwards [Metric.tendsto_nhds.1 this δ hδ] with m h
    exact (Real.dist_eq _ _ ▸ h).le
  have tz : TendstoInMeasure (μ.prod μ) (fun m (_ : T × T) => z m) atTop fun _ => q :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ => hz)
  have key := lim.continuous_comp_prodMk_of_tendstoInMeasure_const gc tz
    fun _ => aemeasurable_const
  refine (tendstoInDistribution_of_tendstoInMeasure_sub _ _ key ?_ fun m =>
    aemeasurable_pi_iff.2 fun i => rescaled_aemeasurable hα hm _ _ _ _ _ _).congr
      (fun _ => ae_eq_rfl) (.of_forall fun ω => funext fun i => ?_)
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (H.close M η hM h0 h1 (ε / 2) (half_pos hε)) (.of_forall fun _ => zero_le) ?_
    filter_upwards [near] with m hm'
    refine measure_mono fun w hw => ?_
    by_contra far
    refine absurd (show ε ≤ ‖_‖ from hw) (not_le.2 ?_)
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hε).le).2 fun i => ?_)
      (half_lt_self hε)
    have hb := box i (z m i) (hm' i)
    have := not_exists.1 (not_exists.1 (not_exists.1 (not_exists.1 far (s i)) (t i)) (a m i)) (b m i)
    rw [not_and_or, not_or, not_lt] at this
    have h := (this.resolve_left (not_not.2 hb)).2
    have e : g (I m w, z m) i = rescaledField (wholeAxis N A w) c (n m) (z m i) := by
      change I m w _ = _
      rw [hI]
      exact congrArg _ (rid i (hm' i))
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs]
    rw [e]
    exact h
  · change L ω _ = _
    rw [hL]
    have : r i (q i) = q i := rid i fun e => by simpa using hδ.le
    simp only [this]
    rfl

/-- The sites ⌊n^(2/3) x⌋ converge to x after scaling. -/
lemma floor_site (hl : Tendsto n atTop atTop) (x : ℝ) :
    Tendsto (fun m => (⌊n m ^ (2 / 3 : ℝ) * x⌋ : ℝ) / n m ^ (2 / 3 : ℝ)) atTop (𝓝 x) := by
  have p : Tendsto (fun m => n m ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hl
  have l : Tendsto (fun m => x - 1 / n m ^ (2 / 3 : ℝ)) atTop (𝓝 x) := by
    simpa [one_div] using tendsto_const_nhds.sub p.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
  · filter_upwards [p.eventually_gt_atTop 0] with m h
    rw [le_div_iff₀ h, sub_mul, one_div_mul_cancel h.ne']
    linarith [Int.lt_floor_add_one (n m ^ (2 / 3 : ℝ) * x)]
  · filter_upwards [p.eventually_gt_atTop 0] with m h
    rw [div_le_iff₀ h]
    linarith [Int.floor_le (n m ^ (2 / 3 : ℝ) * x)]

/-! ### Fields and their values at finitely many points -/

/-- The value of a field at a point. -/
def value (K : Field) (z : Fin 4 → ℝ) : ℝ := K (z 0) (z 1) (z 2) (z 3)

lemma value_measurable (z : Fin 4 → ℝ) : Measurable fun K : Field => value K z :=
  (measurable_pi_apply (z 3)).comp ((measurable_pi_apply (z 2)).comp
    ((measurable_pi_apply (z 1)).comp (measurable_pi_apply (z 0))))

/-- The field with given values. -/
def fromValues (f : (Fin 4 → ℝ) → ℝ) : Field := fun s x t y => f ![s, x, t, y]

lemma fromValues_measurable : Measurable fromValues :=
  measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ =>
    measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma fromValues_value (K : Field) : fromValues (value K) = K := rfl

lemma values_measurable : Measurable value := measurable_pi_iff.2 value_measurable

/-- Extend a vector on the points of I with property p by zero to I. -/
lemma extend_measurable {p : (Fin 4 → ℝ) → Prop} [DecidablePred p] (I : Finset (Fin 4 → ℝ)) :
    Measurable fun (v : I.filter p → ℝ) (z : I) =>
      if h : p z then v ⟨z, Finset.mem_filter.2 ⟨z.2, h⟩⟩ else 0 := by
  refine measurable_pi_iff.2 fun z => ?_
  split
  · exact measurable_pi_apply _
  · exact measurable_const

/-- Two fields that vanish for t ≤ s have one law if they have the same laws at finitely many
points with s < t. -/
theorem ident_of_values {F G : Ω → Field} (mF : Measurable F) (mG : Measurable G)
    (oF : ∀ ω s x t y, t ≤ s → F ω s x t y = 0) (oG : ∀ ω s x t y, t ≤ s → G ω s x t y = 0)
    (h : ∀ I : Finset (Fin 4 → ℝ), (∀ z ∈ I, z 0 < z 2) →
      P.map (fun ω (z : I) => value (F ω) z) = P.map fun ω (z : I) => value (G ω) z) :
    IdentDistrib F G P P := by
  classical
  have m {F : Ω → Field} (mF : Measurable F) (I : Finset (Fin 4 → ℝ)) :
      Measurable fun ω (z : I) => value (F ω) z :=
    measurable_pi_iff.2 fun z => (value_measurable _).comp mF
  have key : IdentDistrib (fun ω z => value (F ω) z) (fun ω z => value (G ω) z) P P := by
    refine (identDistrib_iff_forall_finset_identDistrib (X := fun z ω => value (F ω) z)
      (Y := fun z ω => value (G ω) z) (values_measurable.comp mF).aemeasurable
      (values_measurable.comp mG).aemeasurable).2 fun I => ?_
    have e {F : Ω → Field} (oF : ∀ ω s x t y, t ≤ s → F ω s x t y = 0) :
        (fun ω => I.restrict fun z => value (F ω) z) =
          (fun (v : I.filter (fun z => z 0 < z 2) → ℝ) (z : I) =>
            if h : z.1 0 < z.1 2 then v ⟨z, Finset.mem_filter.2 ⟨z.2, h⟩⟩ else 0) ∘
              fun ω z => value (F ω) z := by
      funext ω z
      simp only [Function.comp]
      split
      · rfl
      · rename_i hz
        exact oF ω _ _ _ _ (not_lt.1 hz)
    rw [e oF, e oG]
    exact (IdentDistrib.mk (m mF _).aemeasurable (m mG _).aemeasurable
      (h _ fun z hz => (Finset.mem_filter.1 hz).2)).comp (extend_measurable I)
  exact key.comp fromValues_measurable

end TetrominoDeposition.Goe
