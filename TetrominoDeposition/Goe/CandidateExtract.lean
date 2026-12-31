/-
Le Chen. T:goe-flat, step 1: along a subsequence the interpolated rewards converge
on all boxes to one continuous field. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.CandidateTarget
public import TetrominoDeposition.Goe.CompactGrid
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TetrominoDeposition.Goe.CompactClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe

/-! ### One subsequence for countably many tight sequences -/

/-- Coordinates that are tight one by one are tight together. -/
lemma tight_product {S : Type*} [MeasurableSpace S] {μ : Measure S} {E : ℕ → Type*}
    [∀ k, TopologicalSpace (E k)] [∀ k, T2Space (E k)] [∀ k, MeasurableSpace (E k)]
    [∀ k, BorelSpace (E k)]
    {J : ℕ → S → ∀ k, E k} (hJ : ∀ m k, AEMeasurable (fun w => J m w k) μ)
    (ht : ∀ k, IsTightMeasureSet (range fun m => μ.map fun w => J m w k)) :
    IsTightMeasureSet (range fun m => μ.map (J m)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨e, he, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose C hC hμ using fun k =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (ht k) (e k) (he k)
  have mC (k : ℕ) : MeasurableSet (C k) := (hC k).isClosed.measurableSet
  refine ⟨univ.pi C, isCompact_univ_pi hC, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hm : AEMeasurable (J m) μ := aemeasurable_pi_iff.2 (hJ m)
  rw [Measure.map_apply_of_aemeasurable hm (MeasurableSet.univ_pi mC).compl]
  calc μ (J m ⁻¹' (univ.pi C)ᶜ) ≤ μ (⋃ k, (fun w => J m w k) ⁻¹' (C k)ᶜ) := by
        refine measure_mono fun w hw => ?_
        have : ¬ ∀ k, J m w k ∈ C k := fun h => hw fun k _ => h k
        push Not at this
        exact mem_iUnion.2 this
    _ ≤ ∑' k, μ ((fun w => J m w k) ⁻¹' (C k)ᶜ) := measure_iUnion_le _
    _ ≤ ∑' k, e k := by
        refine tsum_le_tsum fun k => ?_
        rw [← Measure.map_apply_of_aemeasurable (hJ m k) (mC k).compl]
        exact hμ k _ ⟨m, rfl⟩
    _ ≤ ε := hsum.le

/-- Prokhorov's theorem for a tight sequence of random variables. -/
lemma subsequence {S E : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    [TopologicalSpace E] [T2Space E] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {J : ℕ → S → E}
    (hJ : ∀ m, AEMeasurable (J m) μ) (ht : IsTightMeasureSet (range fun m => μ.map (J m))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (ν : Measure E) (_ : IsProbabilityMeasure ν),
      TendstoInDistribution (fun m => J (φ m)) atTop id (fun _ => μ) ν := by
  have p (m : ℕ) : IsProbabilityMeasure (μ.map (J m)) :=
    (Measure.isProbabilityMeasure_map_iff (hJ m)).2 inferInstance
  let q (m : ℕ) : ProbabilityMeasure E := ⟨μ.map (J m), p m⟩
  have c : IsCompact (closure (range q)) := by
    refine isCompact_closure_of_isTightMeasureSet (ht.subset ?_)
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨m, rfl⟩
  obtain ⟨ν, -, φ, hφ, lim⟩ := c.isSeqCompact fun m => subset_closure (mem_range_self (f := q) m)
  refine ⟨φ, hφ, ν, ν.2, fun m => hJ _, aemeasurable_id, ?_⟩
  convert! lim using 1
  exact congrArg 𝓝 (Subtype.ext Measure.map_id)

/-! ### The boxes -/

instance box_compactSpace (M η : ℝ) : CompactSpace (spaceTimeBox M η) :=
  isCompact_iff_compactSpace.1 (isCompact_box M η)

lemma box_subset {M M' η η' : ℝ} (h1 : M ≤ M') (h2 : η' ≤ η) :
    spaceTimeBox M η ⊆ spaceTimeBox M' η' := fun _ hz => ⟨fun a => (hz.1 a).trans h1, h2.trans hz.2⟩

/-- The k-th of the boxes that exhaust s < t. -/
abbrev nestedBox (k : ℕ) : Set (Fin 4 → ℝ) := spaceTimeBox ((k : ℝ) + 1) (1 / ((k : ℝ) + 1))

lemma nested_mono {k l : ℕ} (h : k ≤ l) : nestedBox k ⊆ nestedBox l := by
  have : (k : ℝ) ≤ l := by exact_mod_cast h
  exact box_subset (by linarith) (one_div_le_one_div_of_le (by positivity) (by linarith))

lemma nested_cofinal (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, spaceTimeBox M η ⊆ nestedBox k := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max M (1 / η))
  refine ⟨k, box_subset ?_ ?_⟩
  · linarith [le_max_left M (1 / η)]
  · rw [one_div_le (by positivity) hη]
    linarith [le_max_right M (1 / η)]

lemma nested_order {k : ℕ} {z : Fin 4 → ℝ} (h : z ∈ nestedBox k) : z 0 < z 2 := by
  have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith [h.2]

/-- Near a point with s < t all points are in one box. -/
lemma nested_nhds {z : Fin 4 → ℝ} (h : z 0 < z 2) : ∃ k : ℕ, nestedBox k ∈ 𝓝 z := by
  obtain ⟨k, hk⟩ := nested_cofinal (‖z‖ + 1) (half_pos (sub_pos.2 h))
  refine ⟨k, mem_of_superset ?_ hk⟩
  have h1 : ∀ᶠ w : Fin 4 → ℝ in 𝓝 z, ‖w‖ < ‖z‖ + 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by linarith)
  have h2 : ∀ᶠ w : Fin 4 → ℝ in 𝓝 z, (z 2 - z 0) / 2 < w 2 - w 0 :=
    continuousAt_const.eventually_lt
      ((continuous_apply 2).sub (continuous_apply 0)).continuousAt (by linarith)
  filter_upwards [h1, h2] with w h1 h2
  exact ⟨fun a => (norm_le_pi_norm w a).trans h1.le, h2.le⟩

/-! ### One field from consistent functions on the boxes -/

/-- One continuous function on each box. -/
abbrev BoxFamily := ∀ k : ℕ, C(nestedBox k, ℝ)

/-- The functions agree on common points. -/
def consistent : Set BoxFamily :=
  {e | ∀ (k : ℕ) (z : nestedBox k), e k z = e (k + 1) ⟨z, nested_mono k.le_succ z.2⟩}

lemma consistent_closed : IsClosed consistent := by
  have : consistent = ⋂ (k : ℕ) (z : nestedBox k),
      {e : BoxFamily | e k z = e (k + 1) ⟨z, nested_mono k.le_succ z.2⟩} := by
    ext e; simp [consistent]
  rw [this]
  exact isClosed_iInter fun k => isClosed_iInter fun z => isClosed_eq
    ((continuous_eval_const z).comp (continuous_apply k))
    ((continuous_eval_const _).comp (continuous_apply (k + 1)))

lemma consistent_le {e : BoxFamily} (he : e ∈ consistent) {k l : ℕ} (h : k ≤ l) {z : Fin 4 → ℝ}
    (hz : z ∈ nestedBox k) : e k ⟨z, hz⟩ = e l ⟨z, nested_mono h hz⟩ := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l h ih => rw [ih]; exact he l ⟨z, _⟩

open Classical in
/-- The common value at a point of some box, and zero elsewhere. -/
def glue (e : BoxFamily) (z : Fin 4 → ℝ) : ℝ :=
  if h : ∃ k, z ∈ nestedBox k then
    if e ∈ consistent then e (Nat.find h) ⟨z, Nat.find_spec h⟩ else 0 else 0

lemma glue_eq {e : BoxFamily} (he : e ∈ consistent) {k : ℕ} {z : Fin 4 → ℝ}
    (hz : z ∈ nestedBox k) : glue e z = e k ⟨z, hz⟩ := by
  classical
  have h : ∃ k, z ∈ nestedBox k := ⟨k, hz⟩
  rw [glue, dite_eq_left h, ite_eq_left he]
  exact consistent_le he (Nat.find_min' h hz) _

lemma glue_not {e : BoxFamily} (he : e ∉ consistent) (z : Fin 4 → ℝ) : glue e z = 0 := by
  unfold glue; simp [he]

lemma glue_off (e : BoxFamily) {z : Fin 4 → ℝ} (h : z 2 ≤ z 0) : glue e z = 0 := by
  unfold glue
  rw [dite_eq_right]
  rintro ⟨k, hk⟩
  exact (nested_order hk).not_ge h

lemma glue_continuousAt (e : BoxFamily) {z : Fin 4 → ℝ} (h : z 0 < z 2) :
    ContinuousAt (glue e) z := by
  by_cases he : e ∈ consistent
  · obtain ⟨k, hk⟩ := nested_nhds h
    refine ContinuousOn.continuousAt (s := nestedBox k) ?_ hk
    rw [continuousOn_iff_continuous_domRestrict]
    exact (e k).continuous.congr fun w => (glue_eq he w.2).symm
  · rw [show glue e = fun _ => 0 from funext (glue_not he)]
    exact continuousAt_const

lemma glue_measurable (z : Fin 4 → ℝ) : Measurable fun e : BoxFamily => glue e z := by
  classical
  unfold glue
  split
  · exact Measurable.ite consistent_closed.measurableSet
      ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)) measurable_const
  · exact measurable_const

/-- The field of a family. -/
def glueField (e : BoxFamily) : Field := fun s x t y => glue e ![s, x, t, y]

lemma glueField_measurable : Measurable glueField :=
  measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ =>
    measurable_pi_iff.2 fun _ => glue_measurable _

lemma glueField_continuous (e : BoxFamily) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ × ℝ => glueField e p.1.1 p.1.2 p.2.1 p.2.2)
      {p | p.1.1 < p.2.1} := by
  intro p hp
  have c : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ => ![p.1.1, p.1.2, p.2.1, p.2.2] := by
    refine continuous_pi fun a => ?_
    fin_cases a <;> simp <;> fun_prop
  exact (ContinuousAt.comp (x := p) (glue_continuousAt e hp) c.continuousAt).continuousWithinAt

/-! ### The limit field -/

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {N : T → ℤ → ℝ≥0 → ℕ} {A : T → ℤ × ℕ → Bool}

/-- The interpolant on a box. -/
def boxField (N : T → ℤ → ℝ≥0 → ℕ) (A : T → ℤ × ℕ → Bool) (c n M η : ℝ) (w : T × T) :
    C(spaceTimeBox M η, ℝ) :=
  ⟨fun z => rescaledField (wholeAxis N A w) c n z,
    (rescaledField_cont _ c n).comp continuous_subtypeVal⟩

/-- **Extraction.** Tightness and closeness on every box give one subsequence and one field. -/
theorem limit_exists {c : ℝ}
    (hc : ∀ M η : ℝ, 1 ≤ M → 0 < η → η ≤ 1 → FieldTight μ N A c M η ∧ FieldClose μ N A c M η)
    {n : ℕ → ℝ} (hn : ∀ m, 0 < n m) (hl : Tendsto n atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (K : Ω → Field), Measurable K ∧ (∀ ω s x t y, t ≤ s → K ω s x t y = 0) ∧
          (∀ ω, ContinuousOn (fun p : (ℝ × ℝ) × ℝ × ℝ => K ω p.1.1 p.1.2 p.2.1 p.2.2)
            {p | p.1.1 < p.2.1}) ∧ LatticeLimit μ N A c (n ∘ φ) P K := by
  have tight (k : ℕ) : (∀ m, AEMeasurable (boxField N A c (n m) (k + 1) (1 / (k + 1)))
      (μ.prod μ)) ∧ IsTightMeasureSet (range fun m =>
        (μ.prod μ).map (boxField N A c (n m) (k + 1) (1 / (k + 1)))) := by
    have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
    obtain ⟨I, h1, h2, h3⟩ := (hc (k + 1) (1 / (k + 1)) (by linarith) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith))).1 n hn hl
    have e (m : ℕ) : I m = boxField N A c (n m) (k + 1) (1 / (k + 1)) :=
      funext fun w => ContinuousMap.ext fun z => h1 m w z
    simp only [e] at h2 h3
    exact ⟨h2, h3⟩
  let J (m : ℕ) (w : T × T) : BoxFamily := fun k => boxField N A c (n m) (k + 1) (1 / (k + 1)) w
  have mJ (m : ℕ) : AEMeasurable (J m) (μ.prod μ) := aemeasurable_pi_iff.2 fun k => (tight k).1 m
  obtain ⟨φ, hφ, ν, pν, lim⟩ := subsequence mJ
    (tight_product (fun m k => (tight k).1 m) fun k => (tight k).2)
  have hG : ∀ᵐ e ∂ν, e ∈ consistent := by
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim.tendsto consistent_closed
    have h2 (m : ℕ) : ((μ.prod μ).map (J (φ m))) consistent = 1 := by
      rw [Measure.map_apply_of_aemeasurable (mJ _) consistent_closed.measurableSet,
        show J (φ m) ⁻¹' consistent = univ from eq_univ_of_forall fun w k z => rfl, measure_univ]
    have h3 : 1 ≤ ν consistent := by simpa [h2] using h1
    exact mem_ae_iff_prob_eq_one consistent_closed.measurableSet |>.2 (prob_le_one.antisymm h3)
  refine ⟨φ, hφ, BoxFamily, inferInstance, ν, pν, glueField, glueField_measurable,
    fun e s x t y h => glue_off e h, glueField_continuous, ⟨fun M η hM h0 h1 => ?_,
      fun M η hM h0 h1 ε hε => ((hc M η hM h0 h1).2 ε hε).comp (hl.comp hφ.tendsto_atTop)⟩⟩
  obtain ⟨k, hk⟩ := nested_cofinal M h0
  let r : C(spaceTimeBox M η, nestedBox k) := ⟨inclusion hk, continuous_inclusion hk⟩
  classical
  refine ⟨fun m => boxField N A c (n (φ m)) M η,
    fun e => if e ∈ consistent then (e k).comp r else 0, fun _ _ _ => rfl, fun e z => ?_, ?_⟩
  · have ez : ![z.1 0, z.1 1, z.1 2, z.1 3] = z.1 := by funext a; fin_cases a <;> rfl
    change _ = glue e ![z.1 0, z.1 1, z.1 2, z.1 3]
    rw [ez]
    by_cases he : e ∈ consistent
    · simp only [he, ite_true]
      rw [glue_eq he (hk z.2)]; rfl
    · simp only [he, ite_false]
      rw [glue_not he]; rfl
  · have g : Continuous fun e : BoxFamily => (e k).comp r :=
      (ContinuousMap.continuous_precomp r).comp (continuous_apply k)
    refine (lim.continuous_comp g).congr (fun m => .of_forall fun w => rfl) ?_
    filter_upwards [hG] with e he
    simp [he]

end TetrominoDeposition.Goe
