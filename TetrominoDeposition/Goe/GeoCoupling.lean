/-
Le Chen. T:goe-flat by the short route: a joint limit of the common array and of
the fresh arrays. Each marginal is the step of the given limit, the copies are independent,
and exact agreement passes to the limit.
-/
module

public import TetrominoDeposition.Goe.CandidateExtract
public import TetrominoDeposition.Goe.GeoComposition
public import TetrominoDeposition.Goe.GeoFresh
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-- The common array, then the fresh ones. -/
def arr (D : ℕ → Set (ℤ × ℤ)) : ℕ → Arrays → Weights
  | 0 => common
  | i + 1 => fresh D i

lemma arr_fair {D : ℕ → Set (ℤ × ℤ)} (hD : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∀ a, FairWeights arrayLaw (arr D a)
  | 0 => common_fair
  | i + 1 => fresh_fair hD i

/-- All fields of one array at one scale. -/
def fields (h : ℝ) (m : ℕ) (w : Weights) : Family := fun k => boxCell h ((k : ℝ) + 1) m w

lemma fields_measurable (h : ℝ) (m : ℕ) : Measurable (fields h m) :=
  Measurable.of_eval fun _ => boxCell_measurable _ _ _

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {w : T → Weights} {φ : ℕ → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ → Ω → ℝ → ℝ → ℝ}

/-- A limit in law of the fields of fair arrays, along a subsequence of the scales, is the step. -/
lemma GeoLimit.identify (H : GeoLimit μ w φ P k) (hw : FairWeights μ w) {h : ℝ}
    (dy : IsDyadic h) (h₀ : 0 < h) (h₁ : h ≤ 1) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {S E : Type} [MeasurableSpace S] [MeasurableSpace E] {ρ : Measure S} [IsProbabilityMeasure ρ]
    {ν : Measure E} [IsProbabilityMeasure ν] {v : ℕ → S → Weights}
    (hv : ∀ m, FairWeights ρ (v m)) {Z : E → Family} (hZ : Measurable Z)
    (con : ∀ᵐ e ∂ν, Z e ∈ Consistent)
    (lim : TendstoInDistribution (fun m θ => fields h (φ (ψ m)) (v m θ)) atTop Z (fun _ => ρ) ν) :
    IdentDistrib (fun e => join (Z e)) (k h) ν P := by
  refine ident_of_vectors (join_measurable.comp hZ) (H.measurable h h₀) fun I => ?_
  let x : I → ℝ := fun s => s.1.1
  let y : I → ℝ := fun s => s.1.2
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ s, (|x s| + |y s|))
  have in₀ (s : I) : |x s| + |y s| < (N : ℝ) + 1 := by
    have := Finset.single_le_sum (f := fun s => |x s| + |y s|) (fun s _ => by positivity)
      (Finset.mem_univ s)
    linarith
  have inx (s : I) : |x s| < (N : ℝ) + 1 := by linarith [in₀ s, abs_nonneg (y s)]
  have iny (s : I) : |y s| < (N : ℝ) + 1 := by linarith [in₀ s, abs_nonneg (x s)]
  have hR : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [N.cast_nonneg (α := ℝ)]
  let g : C(Square ((N : ℝ) + 1), ℝ) × (I → ℝ × ℝ) → I → ℝ := fun p s =>
    p.1 (clamp hR (p.2 s).1, clamp hR (p.2 s).2)
  have hg : Continuous g := by
    refine continuous_pi fun s => ?_
    have c₁ : Continuous fun p : C(Square ((N : ℝ) + 1), ℝ) × (I → ℝ × ℝ) =>
      clamp hR (p.2 s).1 := continuous_projIcc.comp (by fun_prop)
    have c₂ : Continuous fun p : C(Square ((N : ℝ) + 1), ℝ) × (I → ℝ × ℝ) =>
      clamp hR (p.2 s).2 := continuous_projIcc.comp (by fun_prop)
    exact continuous_eval.comp (continuous_fst.prodMk (c₁.prodMk c₂))
  have mono := H.mono.comp hψ
  let z : I → ℝ × ℝ := fun s => (x s, y s)
  let zm : ℕ → I → ℝ × ℝ := fun m s => (site (scale (φ (ψ m))) 0 (startAt (x s) (φ (ψ m))),
    site (scale (φ (ψ m))) (levels h (φ (ψ m))) (endAt h (y s) (φ (ψ m))))
  have tx (s : I) := startAt_tendsto mono (x s)
  have ty (s : I) := endAt_tendsto mono h (y s)
  have hz : Tendsto zm atTop (𝓝 z) := tendsto_pi_nhds.2 fun s => (tx s).prodMk_nhds (ty s)
  have hzm : TendstoInMeasure ρ (fun m (_ : S) => zm m) atTop fun _ => z :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ => hz)
  have l₀ := lim.continuous_comp (continuous_apply N)
  have l₁ := l₀.continuous_comp_prodMk_of_tendstoInMeasure_const hg hzm fun _ => aemeasurable_const
  have l₂ := (H.reads_limit hw dy h₀ h₁ x y).tendsto.comp hψ.tendsto_atTop
  have ev : ∀ᶠ m in atTop, ∀ s, |(zm m s).1| < (N : ℝ) + 1 ∧ |(zm m s).2| < (N : ℝ) + 1 :=
    eventually_all.2 fun s => ((tx s).abs.eventually_lt_const (inx s)).and
      ((ty s).abs.eventually_lt_const (iny s))
  have mr (m : ℕ) := reads_measurable h m x y
  have same := tendsto_nhds_unique l₁.tendsto (l₂.congr' ?_)
  · have same := congrArg (fun q : ProbabilityMeasure (I → ℝ) => (q : Measure (I → ℝ))) same
    refine (Measure.map_congr ?_).trans same
    filter_upwards [con] with e he
    funext s
    have ex : clamp hR (x s) = ⟨x s, abs_le.1 (inx s).le⟩ := projIcc_of_mem _ _
    have ey : clamp hR (y s) = ⟨y s, abs_le.1 (iny s).le⟩ := projIcc_of_mem _ _
    change join (Z e) (x s) (y s) = Z e N (clamp hR (x s), clamp hR (y s))
    rw [ex, ey]
    exact join_eq he N (⟨x s, abs_le.1 (inx s).le⟩, ⟨y s, abs_le.1 (iny s).le⟩)
  · filter_upwards [ev] with m hm
    refine Subtype.ext ?_
    change μ.map (fun τ => reads h (φ (ψ m)) x y (w τ)) = ρ.map _
    have e₁ : μ.map (fun τ => reads h (φ (ψ m)) x y (w τ)) =
        ρ.map (fun θ => reads h (φ (ψ m)) x y (v m θ)) := by
      have a₁ := Measure.map_map (μ := μ) (mr (φ (ψ m))) hw.measurable
      have a₂ := Measure.map_map (μ := ρ) (mr (φ (ψ m))) (hv m).measurable
      rw [hw.map_eq] at a₁
      rw [(hv m).map_eq] at a₂
      exact a₁.symm.trans a₂
    rw [e₁]
    refine congrArg (Measure.map · ρ) (funext fun θ => funext fun s => ?_)
    have ex : clamp hR (zm m s).1 = ⟨_, abs_le.1 (hm s).1.le⟩ := projIcc_of_mem _ _
    have ey : clamp hR (zm m s).2 = ⟨_, abs_le.1 (hm s).2.le⟩ := projIcc_of_mem _ _
    change _ = boxCell h ((N : ℝ) + 1) (φ (ψ m)) (v m θ) (clamp hR (zm m s).1, clamp hR (zm m s).2)
    rw [ex, ey]
    exact (cellField_site h (φ (ψ m)) (v m θ) _ _).symm

/-- **The coupling.** -/
theorem GeoLimit.coupling (H : GeoLimit μ w φ P k) (hw : FairWeights μ w) (hP : PointTail)
    (hM : LatticeModulus) {h : ℝ} (dy : IsDyadic h) (h₀ : 0 < h) (h₁ : h ≤ 1)
    (D : ℕ → ℕ → Set (ℤ × ℤ)) (hD : ∀ m, Pairwise fun i j => Disjoint (D m i) (D m j)) :
    ∃ (ν : Measure (ℕ → Family)) (_ : IsProbabilityMeasure ν),
      (∀ a, IdentDistrib (fun e : ℕ → Family => join (e a)) (k h) ν P) ∧
      (∀ n, iIndepFun (fun (i : Fin n) (e : ℕ → Family) => join (e (i + 1))) ν) ∧
      ∀ (N i : ℕ) (F : Set (Square ((N : ℝ) + 1))) (B : ℝ≥0∞),
        (∀ᶠ m in atTop, arrayLaw {θ | ¬ ∀ z ∈ F, cellField h (φ m) (common θ) z.1 z.2 =
          cellField h (φ m) (fresh (D m) i θ) z.1 z.2} ≤ B) →
        ν {e | ¬ ∀ z ∈ F, join (e 0) z.1 z.2 = join (e (i + 1)) z.1 z.2} ≤ B := by
  let J (m : ℕ) (θ : Arrays) : ℕ → Family := fun a => fields h (φ m) (arr (D m) a θ)
  have fair (m a : ℕ) := arr_fair (hD m) a
  have m₁ (m a : ℕ) : Measurable fun θ => J m θ a :=
    (fields_measurable _ _).comp (fair m a).measurable
  have m₂ (m a k : ℕ) : AEMeasurable (fun θ => J m θ a k) arrayLaw :=
    ((measurable_pi_apply k).comp (m₁ m a)).aemeasurable
  have m₃ (m : ℕ) : AEMeasurable (J m) arrayLaw :=
    (Measurable.of_eval fun a => m₁ m a).aemeasurable
  have tight (a : ℕ) : IsTightMeasureSet (range fun m => arrayLaw.map fun θ => J m θ a) := by
    refine tight_product (fun m k => m₂ m a k) fun k => ?_
    refine (boxCell_tight hP hM h₀ h₁ (R := (k : ℝ) + 1) (by linarith [k.cast_nonneg (α := ℝ)])
      common_fair).subset ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨φ m, ?_⟩
    have a₁ := Measure.map_map (μ := arrayLaw) (boxCell_measurable h ((k : ℝ) + 1) (φ m))
      common_fair.measurable
    have a₂ := Measure.map_map (μ := arrayLaw) (boxCell_measurable h ((k : ℝ) + 1) (φ m))
      (fair m a).measurable
    rw [common_fair.map_eq] at a₁
    rw [(fair m a).map_eq] at a₂
    exact a₁.symm.trans a₂
  obtain ⟨ψ, hψ, ν, pν, lim⟩ := subsequence m₃
    (tight_product (fun m a => (m₁ m a).aemeasurable) tight)
  have good : ∀ᵐ e ∂ν, ∀ a, e a ∈ Consistent := ae_all_iff.2 fun a => by
    have cl : IsClosed {e : ℕ → Family | e a ∈ Consistent} :=
      Consistent.closed.preimage (continuous_apply a)
    have h₁ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim.tendsto cl
    have h₂ (m : ℕ) : (arrayLaw.map (J (ψ m))) {e : ℕ → Family | e a ∈ Consistent} = 1 := by
      rw [Measure.map_apply_of_aemeasurable (m₃ _) cl.measurableSet,
        show J (ψ m) ⁻¹' {e | e a ∈ Consistent} = univ from eq_univ_of_forall fun τ k z => rfl,
        measure_univ]
    have h₃ : 1 ≤ ν {e : ℕ → Family | e a ∈ Consistent} := by simpa [h₂] using h₁
    exact mem_ae_iff_prob_eq_one cl.measurableSet |>.2 (prob_le_one.antisymm h₃)
  refine ⟨ν, pν, fun a => ?_, fun n => ?_, fun N i F B hB => ?_⟩
  · exact H.identify hw dy h₀ h₁ hψ (v := fun m => arr (D (ψ m)) a) (fun m => fair _ _)
      (measurable_pi_apply a) (good.mono fun e he => he a)
      (lim.continuous_comp (continuous_apply a))
  · have ind (m : ℕ) : iIndepFun (fun (i : Fin n) θ => J (ψ m) θ (i + 1)) arrayLaw :=
      ((fresh_independent (hD (ψ m))).precomp (g := fun i : Fin n => (i : ℕ))
        Fin.val_injective).comp (fun _ => fields h (φ (ψ m))) fun _ => fields_measurable _ _
    have cg : Continuous fun (e : ℕ → Family) (i : Fin n) => e (i + 1) := by fun_prop
    have l₁ := (lim.continuous_comp cg).tendsto
    have one (i : Fin n) := (lim.continuous_comp (continuous_apply ((i : ℕ) + 1))).tendsto
    have l₂ := (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 one)
    have : SecondCountableTopology Family := inferInstance
    have : BorelSpace Family := inferInstance
    have : BorelSpace (Fin n → Family) := Pi.borelSpace
    have : T2Space (ProbabilityMeasure (Fin n → Family)) := inferInstance
    have same := tendsto_nhds_unique l₁ (l₂.congr fun m => Subtype.ext
      ((iIndepFun_iff_map_fun_eq_pi_map fun i => (m₁ _ _).aemeasurable).1 (ind m)).symm)
    have same := congrArg (fun q : ProbabilityMeasure (Fin n → Family) =>
      (q : Measure (Fin n → Family))) same
    have base : iIndepFun (fun (i : Fin n) (e : ℕ → Family) => e (i + 1)) ν :=
      (iIndepFun_iff_map_fun_eq_pi_map fun i => (measurable_pi_apply _).aemeasurable).2 same
    exact base.comp (fun _ => join) fun _ => join_measurable
  · let G : Set (ℕ → Family) := {e | ¬ ∀ z ∈ F, e 0 N z = e (i + 1) N z}
    have oG : IsOpen G := by
      have : Gᶜ = ⋂ z ∈ F, {e | e 0 N z = e (i + 1) N z} := by ext; simp [G]
      rw [← isClosed_compl_iff, this]
      exact isClosed_biInter fun z _ => isClosed_eq
        ((continuous_eval_const z).comp ((continuous_apply N).comp (continuous_apply 0)))
        ((continuous_eval_const z).comp ((continuous_apply N).comp (continuous_apply (i + 1))))
    have b := open_bound lim oG (hψ.tendsto_atTop.eventually hB)
    refine (measure_mono_ae ?_).trans b
    filter_upwards [good] with e he hn hz
    refine hn fun z hF => ?_
    rw [join_eq (he 0) N z, join_eq (he (i + 1)) N z]
    exact hz z hF

end Geo
end TetrominoDeposition.Goe
