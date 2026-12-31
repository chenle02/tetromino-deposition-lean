/-
Le Chen. T:goe-flat, step 5: the limit of the coupling at the rational points. The
glued rewards and the rewards of the separate environments have a joint limit along a
subsequence. Its laws are those of the field, the copies are independent, and the agreement
passes to the limit. Book, Chapter 18, L:goe-coupling.
-/
module

public import TetrominoDeposition.Goe.AgreeLattice
import TetrominoDeposition.Goe.CandidateExtract
import TetrominoDeposition.Goe.CandidateSlabs
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace TetrominoDeposition.Goe

open Graphical (Counts)

/-! ### Convergence of laws -/

section Laws

variable {S S' Ω : Type*} [MeasurableSpace S] [MeasurableSpace S'] [MeasurableSpace Ω]
  {μ : Measure S} {ν : Measure S'} {P : Measure Ω} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure P]

lemma limit_of_ident {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {J : ℕ → S → E} {J' : ℕ → S' → E} {Z : Ω → E}
    (h : ∀ m, IdentDistrib (J m) (J' m) μ ν)
    (lim : TendstoInDistribution J atTop Z (fun _ => μ) P) :
    TendstoInDistribution J' atTop Z (fun _ => ν) P := by
  refine ⟨fun m => (h m).aemeasurable_snd, lim.aemeasurable_limit, ?_⟩
  exact lim.tendsto.congr fun m => Subtype.ext (h m).map_eq

lemma limit_subsequence {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {J : ℕ → S → E} {Z : Ω → E}
    (lim : TendstoInDistribution J atTop Z (fun _ => μ) P) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoInDistribution (fun m => J (φ m)) atTop Z (fun _ => μ) P :=
  ⟨fun _ => lim.forall_aemeasurable _, lim.aemeasurable_limit,
    lim.tendsto.comp hφ.tendsto_atTop⟩

/-- A convergent sequence of laws on the line is tight. -/
lemma tight_of_limit {J : ℕ → S → ℝ} {Z : Ω → ℝ}
    (lim : TendstoInDistribution J atTop Z (fun _ => μ) P) :
    IsTightMeasureSet (range fun m => μ.map (J m)) := by
  have p (m : ℕ) : IsProbabilityMeasure (μ.map (J m)) :=
    (Measure.isProbabilityMeasure_map_iff (lim.forall_aemeasurable m)).2 inferInstance
  have c := lim.tendsto.isCompact_insert_range
  refine (isTightMeasureSet_of_isCompact_closure
    (c.closure_of_subset (subset_insert _ _))).subset ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨_, mem_range_self m, rfl⟩

/-- Laws of families of real variables are determined by the finite subfamilies. -/
lemma ident_of_finite {ι : Type*} {X : S → ι → ℝ} {Y : Ω → ι → ℝ} (mX : AEMeasurable X μ)
    (mY : AEMeasurable Y P)
    (h : ∀ I : Finset ι, μ.map (fun w => I.restrict (X w)) = P.map fun w => I.restrict (Y w)) :
    IdentDistrib X Y μ P := by
  refine ⟨mX, mY, ?_⟩
  have p1 : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff mX).2 inferInstance
  have p2 : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff mY).2 inferInstance
  have p3 (I : Finset ι) : IsProbabilityMeasure ((P.map Y).map I.restrict) :=
    (Measure.isProbabilityMeasure_map_iff
      (Finset.measurable_restrict I).aemeasurable).2 inferInstance
  refine IsProjectiveLimit.unique (P := fun I : Finset ι => (P.map Y).map I.restrict)
    (fun I => ?_) fun I => rfl
  change _ = (P.map Y).map I.restrict
  rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable mX,
    AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable mY]
  exact h I

end Laws

/-! ### The joint limit -/

variable {α : unitInterval} {T : Type} [MeasurableSpace T] {μ : Measure T}
  [IsProbabilityMeasure μ] {N : T → Counts} {A : T → Cell.Bits} {n : ℕ → ℝ} {c : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

/-- The centred reward from the time 0 to h at a rational pair. -/
def rationalReward (N : T → Counts) (A : T → Cell.Bits) (c n h : ℝ) (w : T × T) (z : ℚ × ℚ) : ℝ :=
  rescaledReward (wholeAxis N A w) c n 0 h (scaledSite n z.1) (scaledSite n z.2)

omit [MeasurableSpace T] in
lemma rationalReward_eq (N : T → Counts) (A : T → Cell.Bits) (c n h : ℝ) (w : T × T)
    (z : ℚ × ℚ) : rationalReward N A c n h w z =
      (rewardAt (wholeAxis N A w) n h z.1 z.2 - c * n * (h - 0)) / n ^ (1 / 3 : ℝ) := by
  rw [rationalReward, rescaledReward, rewardAt, mul_zero]

/-- In every environment the rewards at the rational pairs have one law. -/
lemma rational_law {T' : Type} [MeasurableSpace T'] {ν : Measure T'} [IsProbabilityMeasure ν]
    {N' : T' → Counts} {A' : T' → Cell.Bits} (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A)
    (hm' : MarkedClocks α ν N' A') (c n h : ℝ) :
    IdentDistrib (rationalReward N A c n h) (rationalReward N' A' c n h) (μ.prod μ)
      (ν.prod ν) := by
  have h1 := rewards_law hα hm hm' (ι := ℚ × ℚ) (fun _ => n * 0) (fun _ => n * h)
    (fun z => scaledSite n z.1) fun z => scaledSite n z.2
  exact h1.comp (u := fun (f : ℚ × ℚ → ℝ) z => (f z - c * n * (h - 0)) / n ^ (1 / 3 : ℝ))
    (measurable_pi_iff.2 fun z => ((measurable_pi_apply z).sub_const _).div_const _)

/-- The pairs of environments, one for each half of the time line, are independent. -/
lemma pair_independent {O : Type} [Fintype O] :
    iIndepFun (fun (o : O) (w : (O → T) × (O → T)) => (w.1 o, w.2 o))
      ((Measure.pi fun _ : O => μ).prod (Measure.pi fun _ => μ)) := by
  have mp := measurePreserving_arrowProdEquivProdArrow T T O (fun _ => μ) (fun _ => μ)
  have mo (o : O) : Measurable fun w : (O → T) × (O → T) => (w.1 o, w.2 o) :=
    (measurable_fst.eval).prodMk measurable_snd.eval
  have ind : iIndepFun (fun (o : O) (e : O → T × T) => e o) (Measure.pi fun _ : O => μ.prod μ) :=
    independent_eval
  refine independent_of_ident (fun o => measurable_pi_apply o) mo ⟨aemeasurable_id,
    (measurable_pi_iff.2 mo).aemeasurable, ?_⟩ ind
  rw [← mp.map_eq, Measure.map_map (measurable_pi_iff.2 mo) mp.measurable]
  rfl

/-- The rational rewards through the reader. -/
def readRational (N : T → Counts) (A : T → Cell.Bits) (c n h : ℝ) (w : T × T) (z : ℚ × ℚ) : ℝ :=
  (readers (fun _ => n * 0) (fun _ => n * h) (fun z : ℚ × ℚ => scaledSite n z.1)
    (fun z => scaledSite n z.2) (wholeAxis N A w) z - c * n * (h - 0)) / n ^ (1 / 3 : ℝ)

omit [IsProbabilityMeasure μ] in
lemma readRational_measurable (hm : MarkedClocks α μ N A) (c n h : ℝ) :
    Measurable (readRational N A c n h) := by
  have h1 := (readers_measurable (fun _ : ℚ × ℚ => n * 0) (fun _ => n * h)
    (fun z => scaledSite n z.1) fun z => scaledSite n z.2).comp (axis_meas hm)
  refine measurable_pi_iff.2 fun z => ?_
  have h2 := (measurable_pi_apply z).comp h1
  exact (h2.sub_const (c * n * (h - 0))).div_const (n ^ (1 / 3 : ℝ))

lemma readRational_ae (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A) (c n h : ℝ) :
    readRational N A c n h =ᵐ[μ.prod μ] rationalReward N A c n h := by
  filter_upwards [readers_ae hα hm (fun _ => n * 0) (fun _ => n * h)
    (fun z : ℚ × ℚ => scaledSite n z.1) fun z => scaledSite n z.2] with w hw
  funext z
  rw [readRational, hw, rationalReward, rescaledReward]

omit [MeasurableSpace T] in
lemma readRational_eval {O : Type} (o : O) (c n h : ℝ) (w : (O → T) × (O → T)) :
    readRational N A c n h (w.1 o, w.2 o) =
      readRational (fun e : O → T => N (e o)) (fun e => A (e o)) c n h w := rfl

/-- The rewards of the separate environments are independent. -/
lemma rational_independent {O ι : Type} [Fintype O] (hα : 0 < (α : ℝ))
    (hm : MarkedClocks α μ N A) {f : ι → O} (hf : Function.Injective f) (c n h : ℝ) :
    iIndepFun (fun i => rationalReward (fun e : O → T => N (e (f i))) (fun e => A (e (f i))) c n h)
      ((Measure.pi fun _ : O => μ).prod (Measure.pi fun _ => μ)) := by
  have h1 := ((pair_independent (μ := μ) (O := O)).precomp hf).comp
    (fun _ => readRational N A c n h) fun _ => readRational_measurable hm c n h
  refine h1.congr fun i => ?_
  filter_upwards [readRational_ae hα (marked_eval hm (f i)) c n h] with w hw
  exact (readRational_eval (f i) c n h w).trans hw

/-- **The limit at the rational pairs.** -/
theorem rational_coupling (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A)
    (hl : Tendsto n atTop atTop) (H : LatticeLimit μ N A c n P K)
    (mK : Measurable K) {h : ℝ} (hh : 0 < h) {l : ℕ} (sel : ℕ → ℤ → Option (Fin l))
    (Q : Fin l → Set (ℚ × ℚ)) (ε : ℝ≥0∞)
    (hε : ∀ᶠ m in atTop, ((Measure.pi fun _ : Option (Fin l) => μ).prod (Measure.pi fun _ => μ))
      {w | ¬ ∀ i, ∀ z ∈ Q i,
        rewardAt (wholeAxis (glueCounts (sel m) N) (glueBits (sel m) A) w) (n m) h z.1 z.2 =
          rewardAt (wholeAxis (fun e : Option (Fin l) → T => N (e (some i)))
            (fun e => A (e (some i))) w) (n m) h z.1 z.2} ≤ ε) :
    ∃ (U : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure U)
      (Y : Option (Fin l) → (ℕ → ℝ) → ℚ × ℚ → ℝ), (∀ o, Measurable (Y o)) ∧
      (∀ o, IdentDistrib (Y o) (fun ω z => K ω 0 z.1 h z.2) U P) ∧
      iIndepFun (fun i => Y (some i)) U ∧
      U {θ | ¬ ∀ i, ∀ z ∈ Q i, Y none θ z = Y (some i) θ z} ≤ ε := by
  classical
  let O := Option (Fin l)
  let ρ : Measure (O → T) := Measure.pi fun _ => μ
  obtain ⟨e⟩ : Nonempty (ℕ ≃ O × (ℚ × ℚ)) := nonempty_equiv_of_countable
  -- the environments at the scale m
  let NN (m : ℕ) (o : O) : (O → T) → Counts :=
    o.elim (glueCounts (sel m) N) fun i e => N (e (some i))
  let AA (m : ℕ) (o : O) : (O → T) → Cell.Bits :=
    o.elim (glueBits (sel m) A) fun i e => A (e (some i))
  have env (m : ℕ) (o : O) : MarkedClocks α ρ (NN m o) (AA m o) := by
    cases o with
    | none => exact marked_glue hm (sel m)
    | some i => exact marked_eval hm (some i)
  let V (m : ℕ) (o : O) := rationalReward (NN m o) (AA m o) c (n m) h
  have mV (m : ℕ) (o : O) : AEMeasurable (V m o) (ρ.prod ρ) :=
    (rational_law hα hm (env m o) c (n m) h).aemeasurable_snd
  -- the finite marginals
  have fin (o : O) (I : Finset (ℚ × ℚ)) : TendstoInDistribution
      (fun m w => I.restrict (V m o w)) atTop
      (fun ω => I.restrict fun z : ℚ × ℚ => K ω 0 z.1 h z.2) (fun _ => ρ.prod ρ) P := by
    have h1 := rewards_limit hα hm H (ι := I) (s := fun _ => 0) (t := fun _ => h)
      (x := fun z => z.1.1) (y := fun z => z.1.2) (fun _ => hh)
      (a := fun m z => scaledSite (n m) z.1.1) (b := fun m z => scaledSite (n m) z.1.2)
      (fun z => floor_site hl _) fun z => floor_site hl _
    exact limit_of_ident (fun m => (rational_law hα hm (env m o) c (n m) h).comp
      (Finset.measurable_restrict I)) h1
  have one (o : O) (z : ℚ × ℚ) : TendstoInDistribution (fun m w => V m o w z) atTop
      (fun ω => K ω 0 z.1 h z.2) (fun _ => ρ.prod ρ) P :=
    (fin o {z}).continuous_comp (g := fun f : ({z} : Finset (ℚ × ℚ)) → ℝ =>
      f ⟨z, Finset.mem_singleton_self z⟩) (continuous_apply _)
  -- the joint limit
  let J (m : ℕ) (w : (O → T) × (O → T)) (k : ℕ) : ℝ := V m (e k).1 w (e k).2
  have mJ (m k : ℕ) : AEMeasurable (fun w => J m w k) (ρ.prod ρ) :=
    (measurable_pi_apply (e k).2).comp_aemeasurable (mV m (e k).1)
  obtain ⟨φ, hφ, U, pU, lim⟩ := subsequence (J := J) (fun m => aemeasurable_pi_iff.2 (mJ m))
    (tight_product mJ fun k => tight_of_limit (one (e k).1 (e k).2))
  let Y (o : O) (θ : ℕ → ℝ) (z : ℚ × ℚ) : ℝ := θ (e.symm (o, z))
  have cY (o : O) : Continuous (Y o) := continuous_pi fun z => continuous_apply _
  have YJ (o : O) (m : ℕ) (w) : Y o (J m w) = V m o w := by
    funext z
    simp only [Y, J, Equiv.apply_symm_apply]
  refine ⟨U, pU, Y, fun o => (cY o).measurable, fun o => ?_, ?_, ?_⟩
  · refine ident_of_finite (cY o).measurable.aemeasurable ?_ fun I => ?_
    · exact (measurable_pi_iff.2 fun z : ℚ × ℚ =>
        (value_measurable ![0, z.1, h, z.2]).comp mK).aemeasurable
    · have h1 := lim.continuous_comp (g := fun θ => I.restrict (Y o θ))
        (continuous_pi fun z => continuous_apply _)
      refine tendstoInDistribution_unique _ h1 ?_
      have h2 := limit_subsequence (fin o I) hφ
      refine (Eq.mp ?_ h2)
      congr 1
      funext m w
      simp only [Function.comp, YJ]
  · have h1 := lim.continuous_comp (g := fun θ (i : Fin l) => Y (some i) θ)
      (continuous_pi fun i => cY (some i))
    refine independent_limit h1 fun m => ?_
    have h2 := rational_independent (O := O) hα hm (f := fun i : Fin l => some i)
      (Option.some_injective _) c (n (φ m)) h
    simp only [Function.comp, YJ]
    exact h2
  · let F : Set (ℕ → ℝ) := {θ | ∀ i, ∀ z ∈ Q i, Y none θ z = Y (some i) θ z}
    have cF : IsClosed F := by
      simp only [F, ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun z => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply _) (continuous_apply _)
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim.tendsto cF.isOpen_compl
    change U Fᶜ ≤ ε
    have h2 : U Fᶜ ≤ liminf (fun m => (ρ.prod ρ).map (J (φ m)) Fᶜ) atTop := by
      refine le_trans (le_of_eq ?_) h1
      change U Fᶜ = U.map id Fᶜ
      rw [Measure.map_id]
    refine h2.trans ?_
    rw [← liminf_const (f := (atTop : Filter ℕ)) ε]
    refine liminf_le_liminf ?_
    filter_upwards [hφ.tendsto_atTop.eventually hε] with m g
    rw [Measure.map_apply_of_aemeasurable (lim.forall_aemeasurable m) cF.isOpen_compl.measurableSet]
    refine le_trans (measure_mono ?_) g
    intro w hw hg
    refine hw fun i z hz => ?_
    rw [YJ, YJ]
    change rationalReward _ _ _ _ _ _ _ = rationalReward _ _ _ _ _ _ _
    rw [rationalReward_eq, rationalReward_eq]
    exact congrArg (fun r => (r - c * n (φ m) * (h - 0)) / n (φ m) ^ (1 / 3 : ℝ)) (hg i z hz)

end TetrominoDeposition.Goe
