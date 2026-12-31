/-
Le Chen. T:goe-flat by the short route: general facts on convergence in law of
independent pairs, on joint distribution functions, and on processes with two parameters.
-/
module

public import TetrominoDeposition.Goe.GeoStripLimit
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Goe
namespace Geo

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### Convergence in law -/

section

variable {E F : Type} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
  {X : ℕ → T → E} {Z : Ω → E} {Y : ℕ → T → F} {Z' : Ω → F}

/-- An eventual bound for an open set passes to the limit. -/
lemma open_bound [HasOuterApproxClosed E] (lim : TendstoInDistribution X atTop Z (fun _ => μ) P)
    {G : Set E} (hG : IsOpen G) {B : ℝ≥0∞} (h : ∀ᶠ m in atTop, μ {τ | X m τ ∈ G} ≤ B) :
    P {ω | Z ω ∈ G} ≤ B := by
  have k := ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim.tendsto hG
  have e : P {ω | Z ω ∈ G} = (P.map Z) G :=
    (Measure.map_apply_of_aemeasurable lim.aemeasurable_limit hG.measurableSet).symm
  rw [e]
  refine k.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
  filter_upwards [h] with m hm
  refine le_trans (le_of_eq ?_) hm
  exact Measure.map_apply_of_aemeasurable (lim.forall_aemeasurable m) hG.measurableSet

/-- A closed set has in the limit at least its limiting probability. -/
lemma closed_bound [HasOuterApproxClosed E]
    (lim : TendstoInDistribution X atTop Z (fun _ => μ) P) {G : Set E} (hG : IsClosed G)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, μ {τ | X m τ ∈ G} ≤ P {ω | Z ω ∈ G} + δ := by
  have k := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim.tendsto hG
  have e : (P.map Z) G = P {ω | Z ω ∈ G} :=
    Measure.map_apply_of_aemeasurable lim.aemeasurable_limit hG.measurableSet
  have lt : limsup (fun m => (μ.map (X m)) G) atTop < P {ω | Z ω ∈ G} + δ :=
    (k.trans_eq e).trans_lt (ENNReal.lt_add_right (measure_ne_top _ _) hδ.ne')
  filter_upwards [eventually_lt_of_limsup_lt lt] with m hm
  refine le_trans (le_of_eq ?_) hm.le
  exact (Measure.map_apply_of_aemeasurable (lim.forall_aemeasurable m) hG.measurableSet).symm

end

/-- Two independent sequences converge jointly to independent limits. -/
lemma pair_limit {E F : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] [SecondCountableTopology F]
    {X : ℕ → T → E} {Z : Ω → E} {Y : ℕ → T → F} {Z' : Ω → F}
    (h : TendstoInDistribution X atTop Z (fun _ => μ) P)
    (h' : TendstoInDistribution Y atTop Z' (fun _ => μ) P) :
    TendstoInDistribution (fun m (p : T × T) => (X m p.1, Y m p.2)) atTop
      (fun q : Ω × Ω => (Z q.1, Z' q.2)) (fun _ => μ.prod μ) (P.prod P) := by
  have a (m : ℕ) : AEMeasurable (fun p : T × T => (X m p.1, Y m p.2)) (μ.prod μ) :=
    ((h.forall_aemeasurable m).comp_fst).prodMk ((h'.forall_aemeasurable m).comp_snd)
  have b : AEMeasurable (fun q : Ω × Ω => (Z q.1, Z' q.2)) (P.prod P) :=
    (h.aemeasurable_limit.comp_fst).prodMk h'.aemeasurable_limit.comp_snd
  refine ⟨a, b, ?_⟩
  have k := (ProbabilityMeasure.continuous_prod.tendsto _).comp
    (h.tendsto.prodMk_nhds h'.tendsto)
  convert k using 1
  · funext m
    exact Subtype.ext (Measure.map_prod_map_of_aemeasurable _ _ (h.forall_aemeasurable m)
      (h'.forall_aemeasurable m)).symm
  · exact congrArg 𝓝 (Subtype.ext
      (Measure.map_prod_map_of_aemeasurable _ _ h.aemeasurable_limit h'.aemeasurable_limit).symm)

/-! ### Joint distribution functions -/

/-- The joint distribution function is continuous from the right. -/
lemma right_limit {ι : Type} [Fintype ι] {X : Ω → ι → ℝ} (hX : Measurable X) {c : ι → ℝ}
    {A : ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → A ≤ P {ω | ∀ a, X ω a ≤ c a + ε}) :
    A ≤ P {ω | ∀ a, X ω a ≤ c a} := by
  let D (n : ℕ) : Set Ω := {ω | ∀ a, X ω a ≤ c a + 1 / ((n : ℝ) + 1)}
  have mD (n : ℕ) : MeasurableSet (D n) := by
    have : D n = ⋂ a, {ω | X ω a ≤ c a + 1 / ((n : ℝ) + 1)} := by ext; simp [D]
    rw [this]
    exact MeasurableSet.iInter fun a =>
      measurableSet_le ((measurable_pi_apply a).comp hX) measurable_const
  have an : Antitone D := fun m n hmn ω hω a => (hω a).trans (by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by exact_mod_cast Nat.succ_le_succ hmn : (m : ℝ) + 1 ≤ n + 1)
    linarith)
  have e : {ω | ∀ a, X ω a ≤ c a} = ⋂ n, D n := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, D]
    refine ⟨fun h n a => (h a).trans (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]),
      fun h a => le_of_forall_pos_le_add fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [h n a]
  rw [e, an.measure_iInter (fun n => (mD n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun n => h _ (by positivity)

/-- The joint distribution functions determine the law of a vector. -/
lemma law_of_cdf {ι : Type} [Fintype ι] {ν ν' : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (h : ∀ c : ι → ℝ, ν {x | ∀ a, x a ≤ c a} = ν' {x | ∀ a, x a ≤ c a}) :
    ν = ν' := by
  let C : ι → Set (Set ℝ) := fun _ => range Iic
  have g : (inferInstance : MeasurableSpace (ι → ℝ)) =
      MeasurableSpace.generateFrom (pi univ '' pi univ C) := by
    refine (generateFrom_eq_pi (fun _ => ?_) fun _ => ?_).symm
    · rw [BorelSpace.measurable_eq (α := ℝ)]; exact (borel_eq_generateFrom_Iic ℝ).symm
    · refine ⟨fun n : ℕ => Iic (n : ℝ), fun n => mem_range_self _, ?_⟩
      exact eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge x)
  refine ext_of_generate_finite _ g (IsPiSystem.pi fun _ => ?_) ?_ (by simp)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    exact ⟨a ⊓ b, Iic_inter_Iic.symm⟩
  · rintro _ ⟨s, hs, rfl⟩
    choose c hc using fun a => hs a (mem_univ a)
    have e : pi univ s = {x | ∀ a, x a ≤ c a} := by
      ext x
      simp only [mem_univ_pi, ← hc, mem_Iic, mem_ofPred_eq]
    rw [e]
    exact h c

/-- Two processes with two parameters, on two spaces, with equal finite-dimensional laws. -/
lemma ident_of_vectors {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : Ω → ℝ → ℝ → ℝ} {Y : Ω' → ℝ → ℝ → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ I : Finset (ℝ × ℝ), P.map (fun ω (a : I) => X ω a.1.1 a.1.2) =
      P'.map (fun ω (a : I) => Y ω a.1.1 a.1.2)) : IdentDistrib X Y P P' := by
  have flat {O : Type} [MeasurableSpace O] {X : O → ℝ → ℝ → ℝ} (hX : Measurable X) :
      Measurable fun ω (a : ℝ × ℝ) => X ω a.1 a.2 := Measurable.of_eval fun a =>
    (measurable_pi_apply a.2).comp ((measurable_pi_apply a.1).comp hX)
  have mc : Measurable fun (f : ℝ × ℝ → ℝ) (x y : ℝ) => f (x, y) :=
    Measurable.of_eval fun x => Measurable.of_eval fun y => measurable_pi_apply _
  have k₁ : IsProjectiveLimit (P.map fun ω (a : ℝ × ℝ) => X ω a.1 a.2)
      fun I => P.map fun ω (a : I) => X ω a.1.1 a.1.2 := fun I =>
    Measure.map_map (Finset.measurable_restrict I) (flat hX)
  have k₂ : IsProjectiveLimit (P'.map fun ω (a : ℝ × ℝ) => Y ω a.1 a.2)
      fun I => P.map fun ω (a : I) => X ω a.1.1 a.1.2 := fun I =>
    (Measure.map_map (Finset.measurable_restrict I) (flat hY)).trans (h I).symm
  have (I : Finset (ℝ × ℝ)) : IsFiniteMeasure (P.map fun ω (a : I) => X ω a.1.1 a.1.2) :=
    inferInstance
  exact (IdentDistrib.mk (flat hX).aemeasurable (flat hY).aemeasurable (k₁.unique k₂)).comp mc

/-! ### The supremum of a continuous function -/

lemma sup_rational {f : ℝ → ℝ} (hf : Continuous f) : ⨆ z, f z = ⨆ q : ℚ, f q := by
  have cl {B : ℝ} (h : ∀ q : ℚ, f q ≤ B) (z : ℝ) : f z ≤ B :=
    (isClosed_le hf continuous_const).closure_subset_iff.2 (by rintro _ ⟨q, rfl⟩; exact h q)
      (Rat.denseRange_cast (𝕜 := ℝ) z)
  by_cases h : BddAbove (range fun q : ℚ => f q)
  · have h' : BddAbove (range f) := by
      obtain ⟨B, hB⟩ := h
      exact ⟨B, by rintro _ ⟨z, rfl⟩; exact cl (fun q => hB ⟨q, rfl⟩) z⟩
    exact le_antisymm (ciSup_le (cl fun q => le_ciSup h q)) (ciSup_le fun q => le_ciSup h' (q : ℝ))
  · have h' : ¬ BddAbove (range f) := fun ⟨B, hB⟩ =>
      h ⟨B, by rintro _ ⟨q, rfl⟩; exact hB ⟨(q : ℝ), rfl⟩⟩
    rw [iSup, iSup, Real.sSup_of_not_bddAbove h, Real.sSup_of_not_bddAbove h']

end Geo
end TetrominoDeposition.Goe
