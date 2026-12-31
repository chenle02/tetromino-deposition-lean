/-
Le Chen. For L:goe-stationary: a criterion for convergence in law on the continuous functions
on the line. The laws at finitely many sites converge, and the modulus of continuity on each
interval is small in probability. No model. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.StationaryTarget
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ENNReal

namespace TetrominoDeposition.Goe.Scaling

/-- An open set contains, with each path, all paths near it on some interval [-k,k]. -/
lemma open_path {G : Set C(ℝ, ℝ)} (hG : IsOpen G) {f : C(ℝ, ℝ)} (hf : f ∈ G) :
    ∃ k : ℕ, ∀ g : C(ℝ, ℝ), (∀ x ∈ Icc (-(k : ℝ)) k, |g x - f x| ≤ 3 / (k + 1)) → g ∈ G := by
  by_contra hn
  push Not at hn
  choose g hg hgG using hn
  have : Tendsto g atTop (𝓝 f) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop ⌈R⌉₊] with k h1 h2 x hx
    have hx' : |x| ≤ k := by
      have := hR hx
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      exact this.trans (Nat.ceil_le.1 h2)
    rw [dist_comm, Real.dist_eq]
    refine (hg k x (abs_le.1 hx')).trans_lt ?_
    have hk : (m : ℝ) ≤ k := by exact_mod_cast h1
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hm
    nlinarith
  obtain ⟨k, hk⟩ := (this.eventually (hG.mem_nhds hf)).exists
  exact hgG k hk

/-- The path moves by at most e between points of [-k,k] at distance at most d. -/
def SteadyOn (k : ℕ) (d e : ℝ) (f : C(ℝ, ℝ)) : Prop :=
  ∀ x ∈ Icc (-(k : ℝ)) k, ∀ y ∈ Icc (-(k : ℝ)) k, |x - y| ≤ d → |f x - f y| ≤ e

lemma steady_exists (k : ℕ) {e : ℝ} (he : 0 < e) (f : C(ℝ, ℝ)) :
    ∃ m : ℕ, SteadyOn k (1 / (m + 1)) e f := by
  have u := isCompact_Icc.uniformContinuousOn_of_continuous
    (f.continuous.continuousOn (s := Icc (-(k : ℝ)) k))
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff_le.1 u e he
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd
  exact ⟨m, fun x hx y hy hxy => h x hx y hy (hxy.trans hm.le)⟩

/-- The points j/(m+1) in [-k,k]. -/
def meshPoints (k m : ℕ) : Finset ℝ :=
  (Finset.Icc (-((k * (m + 1) : ℕ) : ℤ)) ((k * (m + 1) : ℕ) : ℤ)).image
    fun j : ℤ => (j : ℝ) / (m + 1)

lemma mesh_near (k m : ℕ) {x : ℝ} (hx : x ∈ Icc (-(k : ℝ)) k) :
    ∃ y ∈ meshPoints k m, y ∈ Icc (-(k : ℝ)) k ∧ |x - y| ≤ 1 / (m + 1) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h1 : -((k * (m + 1) : ℕ) : ℤ) ≤ ⌊x * (m + 1)⌋ := by
    rw [Int.le_floor]
    push_cast
    nlinarith [hx.1]
  have h2 : ⌊x * (m + 1)⌋ ≤ ((k * (m + 1) : ℕ) : ℤ) := by
    rw [← Int.cast_le (R := ℝ)]
    refine (Int.floor_le _).trans ?_
    push_cast
    nlinarith [hx.2]
  have a := Int.floor_le (x * (m + 1))
  have b := Int.lt_floor_add_one (x * (m + 1))
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨h1, h2⟩), ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hm]
    have : ((-((k * (m + 1) : ℕ) : ℤ) : ℤ) : ℝ) ≤ ⌊x * (m + 1)⌋ := by exact_mod_cast h1
    push_cast at this
    linarith
  · rw [div_le_iff₀ hm]
    have : ((⌊x * (m + 1)⌋ : ℤ) : ℝ) ≤ (((k * (m + 1) : ℕ) : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at this
    linarith
  · have e : x - (⌊x * (m + 1)⌋ : ℝ) / (m + 1) = (x * (m + 1) - ⌊x * (m + 1)⌋) / (m + 1) := by
      field_simp
    rw [e, abs_of_nonneg (div_nonneg (by linarith) hm.le)]
    exact div_le_div_of_nonneg_right (by linarith) hm.le

/-- The values of a path at finitely many sites. -/
def curveValues (J : Finset ℝ) (f : C(ℝ, ℝ)) : J → ℝ := fun x => f x

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The criterion.** -/
theorem tendsto_paths {X : ℝ → Ω → C(ℝ, ℝ)} {β : Measure C(ℝ, ℝ)} [IsProbabilityMeasure β]
    (hX : ∀ n, Measurable (X n))
    (sites : ∀ J : Finset ℝ, ∀ U : Set (J → ℝ), IsOpen U →
      β (curveValues J ⁻¹' U) ≤ atTop.liminf fun n => μ {ω | curveValues J (X n ω) ∈ U})
    (osc : ∀ (k : ℕ) (e : ℝ), 0 < e → ∀ η : ℝ≥0∞, 0 < η → ∃ d : ℝ, 0 < d ∧
      ∀ᶠ n in atTop, μ {ω | ¬ SteadyOn k d e (X n ω)} ≤ η) :
    TendstoInDistribution X atTop id (fun _ => μ) β := by
  refine ⟨fun n => (hX n).aemeasurable, aemeasurable_id, ?_⟩
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
  have hl : (atTop.liminf fun n => ((μ.map (X n)) G)) = atTop.liminf fun n => μ (X n ⁻¹' G) := by
    congr 1
    funext n
    exact Measure.map_apply (hX n) hG.measurableSet
  change β.map id G ≤ atTop.liminf fun n => (μ.map (X n)) G
  rw [Measure.map_id, hl]
  let ε : ℕ → ℝ := fun k => 1 / (k + 1)
  have hε (k : ℕ) : 0 < ε k := by simp only [ε]; positivity
  let A : ℕ → Set C(ℝ, ℝ) := fun k =>
    {f | ∀ g : C(ℝ, ℝ), (∀ x ∈ Icc (-(k : ℝ)) k, |g x - f x| ≤ 3 / (k + 1)) → g ∈ G}
  have mA : Monotone A := fun k l hkl f hf g hg => hf g fun x hx => by
    have h : (k : ℝ) ≤ l := by exact_mod_cast hkl
    exact (hg x ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have uA : G = ⋃ k, A k := by
    ext f
    rw [mem_iUnion]
    refine ⟨fun hf => open_path hG hf, fun ⟨k, hk⟩ => hk f fun x _ => ?_⟩
    rw [sub_self, abs_zero]
    positivity
  conv_lhs => rw [uA]
  refine le_of_tendsto (tendsto_measure_iUnion_atTop mA) (.of_forall fun k => ?_)
  -- fix the interval, and refine the mesh
  let B : ℕ → Set C(ℝ, ℝ) := fun m => A k ∩ {f | SteadyOn k (1 / (m + 1)) (ε k) f}
  have mB : Monotone B := fun m l hml f hf => ⟨hf.1, fun x hx y hy hxy => hf.2 x hx y hy
    (hxy.trans (one_div_le_one_div_of_le (by positivity) (by
      have : (m : ℝ) ≤ l := by exact_mod_cast hml
      linarith)))⟩
  have uB : A k = ⋃ m, B m := by
    ext f
    rw [mem_iUnion]
    exact ⟨fun hf => (steady_exists k (hε k) f).imp fun m hm => ⟨hf, hm⟩, fun ⟨m, hm⟩ => hm.1⟩
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  obtain ⟨d, hd, ho⟩ := osc k (ε k) (hε k) η (by exact_mod_cast hη)
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hd
  change β (A k) ≤ _
  conv_lhs => rw [uB]
  refine le_of_tendsto (tendsto_measure_iUnion_atTop mB) ?_
  filter_upwards [eventually_ge_atTop m₀] with m hm
  -- the open condition on the values at the mesh
  let U : Set (meshPoints k m → ℝ) := ⋃ f ∈ B m, {v | ∀ x, |v x - f x| < ε k}
  have hU : IsOpen U := isOpen_biUnion fun f _ => by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun x =>
      isOpen_lt ((continuous_apply x).sub continuous_const).abs continuous_const
  have h1 : β (B m) ≤ β (curveValues (meshPoints k m) ⁻¹' U) := measure_mono fun f hf =>
    mem_biUnion hf fun x => by simp [curveValues, hε k]
  refine (h1.trans (sites _ U hU)).trans ?_
  have h2 : ∀ᶠ n in atTop, μ {ω | curveValues (meshPoints k m) (X n ω) ∈ U} ≤
      μ (X n ⁻¹' G) + η := by
    filter_upwards [ho] with n hn
    refine (measure_mono (t := X n ⁻¹' G ∪ {ω | ¬ SteadyOn k d (ε k) (X n ω)}) ?_).trans
      ((measure_union_le _ _).trans (add_le_add_right hn _))
    intro ω hω
    by_cases hs : SteadyOn k d (ε k) (X n ω)
    swap
    · exact Or.inr hs
    left
    obtain ⟨f, hf, hv⟩ := mem_iUnion₂.1 hω
    refine hf.1 (X n ω) fun x hx => ?_
    obtain ⟨y, hy, hy', hxy⟩ := mesh_near k m hx
    have hd' : 1 / ((m : ℝ) + 1) ≤ d := by
      refine (one_div_le_one_div_of_le (by positivity) ?_).trans hm₀.le
      have : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have a := hs x hx y hy' (hxy.trans hd')
    have b : |X n ω y - f y| < ε k := hv ⟨y, hy⟩
    have c := hf.2 y hy' x hx (by rw [abs_sub_comm]; exact hxy)
    have e3 : (3 : ℝ) / (k + 1) = ε k + ε k + ε k := by simp only [ε]; ring
    rw [e3]
    calc |X n ω x - f x| = |(X n ω x - X n ω y) + (X n ω y - f y) + (f y - f x)| := by ring_nf
      _ ≤ _ := (abs_add_three _ _ _).trans (by linarith)
  refine (liminf_le_liminf h2).trans ?_
  have hη' : ((η : ℝ≥0) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  exact (liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)).le

end TetrominoDeposition.Goe.Scaling
