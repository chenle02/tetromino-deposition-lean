/-
Le Chen. T:goe-flat, step 4: the restrictions of the field to time slabs with
disjoint interiors are independent. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.CandidateSymmetry
public import TetrominoDeposition.Shells.Diameter.Regions
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Independence.Process.Basic
import TetrominoDeposition.Shells.ClockLaw.Closure
import TetrominoDeposition.Shells.AxisShift.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells (Launch RegularAxis)
open Shells.Diameter (Region ClockLaw)

/-! ### Independence and limits -/

/-- Independence passes to limits in law. -/
theorem independent_limit {S Ω ι : Type*} [Fintype ι] [MeasurableSpace S] [MeasurableSpace Ω]
    {ρ : Measure S} [IsProbabilityMeasure ρ] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ι → Type*} [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace.MetrizableSpace (E i)]
    [∀ i, SecondCountableTopology (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {X : ℕ → S → ∀ i, E i} {Z : Ω → ∀ i, E i}
    (lim : TendstoInDistribution X atTop Z (fun _ => ρ) P)
    (hX : ∀ m, iIndepFun (fun i w => X m w i) ρ) : iIndepFun (fun i ω => Z ω i) P := by
  have mX (m : ℕ) (i : ι) : AEMeasurable (fun w => X m w i) ρ :=
    aemeasurable_pi_iff.1 (lim.forall_aemeasurable m) i
  have mZ (i : ι) : AEMeasurable (fun ω => Z ω i) P := aemeasurable_pi_iff.1 lim.aemeasurable_limit i
  have pX (m : ℕ) (i : ι) : IsProbabilityMeasure (ρ.map fun w => X m w i) :=
    (Measure.isProbabilityMeasure_map_iff (mX m i)).2 inferInstance
  have pZ (i : ι) : IsProbabilityMeasure (P.map fun ω => Z ω i) :=
    (Measure.isProbabilityMeasure_map_iff (mZ i)).2 inferInstance
  have h1 (i : ι) : Tendsto (β := ProbabilityMeasure (E i))
      (fun m => ⟨ρ.map fun w => X m w i, pX m i⟩) atTop (𝓝 ⟨P.map fun ω => Z ω i, pZ i⟩) :=
    (lim.continuous_comp (continuous_apply i)).tendsto
  have h2 := (ProbabilityMeasure.continuous_pi (α := E)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.2 h1)
  have h3 := tendsto_nhds_unique lim.tendsto (h2.congr fun m => Subtype.ext
    ((iIndepFun_iff_map_fun_eq_pi_map (mX m)).1 (hX m)).symm)
  exact (iIndepFun_iff_map_fun_eq_pi_map mZ).2 (congrArg Subtype.val h3)

/-- Local vectors on separate regions are independent. -/
theorem independent_vectors {ν : Measure AxisZ} [IsProbabilityMeasure ν] (law : ClockLaw ν)
    {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, MeasurableSpace (E i)] (D : ι → Region)
    (h1 : ∀ i, (D i).lo < (D i).hi) (h2 : ∀ i j, i ≠ j → (D i).apart (D j))
    {V : ∀ i, AxisZ → E i} (mV : ∀ i, Measurable (V i)) (lV : ∀ i, (D i).Local (V i)) :
    iIndepFun V ν := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro J S hS
  let S' (i : ι) : Set (E i) := if i ∈ J then S i else univ
  have mS (i : ι) : MeasurableSet (S' i) := by
    by_cases h : i ∈ J
    · simp only [S', h, ite_true]; exact hS i h
    · simp only [S', h, ite_false]; exact MeasurableSet.univ
  let g (i : ι) : AxisZ → ℝ := (V i ⁻¹' S' i).indicator 1
  have ind := law.separate ι D h1 h2 g
    (fun i => measurable_one.indicator (mV i (mS i))) fun i X Y hX hY h => by
      have := lV i X Y hX hY h
      simp only [g, indicator, mem_preimage, this, Pi.one_apply]
  have e (i : ι) (hi : i ∈ J) : g i ⁻¹' {1} = V i ⁻¹' S i := by
    ext X
    by_cases h : V i X ∈ S i <;> simp [g, S', hi, indicator, h]
  have := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 ind) J (sets := fun _ => {1})
    fun _ _ => measurableSet_singleton _
  rw [iInter₂_congr e, Finset.prod_congr rfl fun i hi => congrArg ν (e i hi)] at this
  exact this

/-! ### The slabs of the field -/

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {α : unitInterval} {N : T → ℤ → ℝ≥0 → ℕ} {A : T → ℤ × ℕ → Bool}
  {c : ℝ} {n : ℕ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

/-- The rewards in separate time slabs are independent. -/
theorem rewards_independent (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A) {k : ℕ}
    {r : Fin (k + 1) → ℝ} (hr : Monotone r) {J : Fin k → Type} (s t : ∀ i, J i → ℝ)
    (a b : ∀ i, J i → ℤ) (h1 : ∀ i z, s i z < t i z) (h2 : ∀ i z, r i.castSucc ≤ s i z)
    (h3 : ∀ i z, t i z ≤ r i.succ) :
    iIndepFun (fun (i : Fin k) w (z : J i) =>
      cutReward (wholeAxis N A w) (s i z) (t i z) (a i z) (b i z)) (μ.prod μ) := by
  classical
  have mX : Measurable (wholeAxis N A) := axis_meas hm
  have : IsProbabilityMeasure ((μ.prod μ).map (wholeAxis N A)) :=
    (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).2 inferInstance
  let D (i : Fin k) : Region := if r i.castSucc < r i.succ then
    ⟨-r i.succ, -r i.castSucc, univ⟩ else ⟨0, 1, ∅⟩
  have ind := independent_vectors
    (Shells.clockLawSupply Shells.axisShift.{0} α T μ N A hm) D (fun i => by
      by_cases h : r i.castSucc < r i.succ
      · simp only [D, h, ite_true]; linarith
      · simp only [D, h, ite_false]; exact one_pos) (fun i j hij => by
      by_cases h : r i.castSucc < r i.succ
      · by_cases h' : r j.castSucc < r j.succ
        · simp only [D, h, h', ite_true, Region.apart]
          rcases lt_or_gt_of_ne hij with l | l
          · right; left
            exact neg_le_neg (hr (by rw [Fin.le_def]; simp; omega))
          · left
            exact neg_le_neg (hr (by rw [Fin.le_def]; simp; omega))
        · simp [D, h', Region.apart]
      · simp [D, h, Region.apart])
    (V := fun i => readers (s i) (t i) (a i) (b i)) (fun i => readers_measurable _ _ _ _)
    fun i X Y hX hY h => funext fun z => by
      have hi : r i.castSucc < r i.succ := (h2 i z).trans_lt ((h1 i z).trans_le (h3 i z))
      simp only [D, hi, ite_true] at h
      exact pairReader_congr hX hY (rewards_local (fun u hu q =>
        h u ⟨by linarith [hu.1, h3 i z], by linarith [hu.2, h2 i z]⟩ q (mem_univ _)) _ _)
  have ind' : iIndepFun (fun i w => readers (s i) (t i) (a i) (b i) (wholeAxis N A w))
      (μ.prod μ) := by
    have mR (i : Fin k) := readers_measurable (s i) (t i) (a i) (b i)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i => ((mR i).comp mX).aemeasurable).2 ?_
    have h := (iIndepFun_iff_map_fun_eq_pi_map fun i => (mR i).aemeasurable).1 ind
    refine (Measure.map_map (measurable_pi_iff.2 mR) mX).symm.trans
      (h.trans (congrArg Measure.pi (funext fun i => ?_)))
    exact Measure.map_map (mR i) mX
  exact ind'.congr fun i => readers_ae hα hm (s i) (t i) (a i) (b i)

/-- **Independent slabs.** -/
theorem field_slabs (hα : 0 < (α : ℝ)) (hm : MarkedClocks α μ N A)
    (hn : ∀ m, 0 < n m) (hl : Tendsto n atTop atTop) (H : LatticeLimit μ N A c n P K)
    (mK : Measurable K)
    (off : ∀ ω s x t y, t ≤ s → K ω s x t y = 0) (k : ℕ) (r : Fin (k + 1) → ℝ)
    (hr : Monotone r) :
    iIndepFun (fun (i : Fin k) ω => slab (r i.castSucc) (r i.succ) (K ω)) P := by
  classical
  have mS (i : Fin k) (z : Fin 4 → ℝ) :
      Measurable fun ω => value (slab (r i.castSucc) (r i.succ) (K ω)) z := by
    unfold value slab
    split
    · exact (value_measurable z).comp mK
    · exact measurable_const
  suffices key : iIndepFun (fun (i : Fin k) ω z =>
      value (slab (r i.castSucc) (r i.succ) (K ω)) z) P from
    key.comp (fun _ => fromValues) fun _ => fromValues_measurable
  refine iIndepFun.iIndepFun_process mS fun I J₀ => ?_
  -- all indices at once
  suffices all : ∀ J : Fin k → Finset (Fin 4 → ℝ), iIndepFun (fun (i : Fin k) ω (z : J i) =>
      value (slab (r i.castSucc) (r i.succ) (K ω)) z) P by
    have := (all fun i => if h : i ∈ I then J₀ ⟨i, h⟩ else ∅).precomp
      (g := fun i : I => i.1) Subtype.val_injective
    exact this.comp (fun i v (z : J₀ i) => v ⟨z.1, by rw [dite_eq_left i.2]; exact z.2⟩) fun i =>
      measurable_pi_iff.2 fun z => measurable_pi_apply _
  intro J
  let good (i : Fin k) (z : Fin 4 → ℝ) : Prop :=
    z 0 < z 2 ∧ r i.castSucc ≤ z 0 ∧ z 2 ≤ r i.succ
  let G (i : Fin k) : Finset (Fin 4 → ℝ) := (J i).filter (good i)
  have hG (i : Fin k) (z : G i) : good i z := (Finset.mem_filter.1 z.2).2
  let site (m : ℕ) (x : ℝ) : ℤ := ⌊n m ^ (2 / 3 : ℝ) * x⌋
  have lim := rewards_limit hα hm H (ι := Σ i, G i) (s := fun z => z.2.1 0) (t := fun z => z.2.1 2)
    (x := fun z => z.2.1 1) (y := fun z => z.2.1 3) (fun z => (hG z.1 z.2).1)
    (a := fun m z => site m (z.2.1 1)) (b := fun m z => site m (z.2.1 3))
    (fun z => floor_site hl _) fun z => floor_site hl _
  have cur : Continuous fun (v : (Σ i, G i) → ℝ) (i : Fin k) (z : G i) => v ⟨i, z⟩ :=
    continuous_pi fun i => continuous_pi fun z => continuous_apply _
  have ind : iIndepFun (fun (i : Fin k) ω (z : G i) => value (K ω) z) P := by
    refine independent_limit (lim.continuous_comp cur) fun m => ?_
    have h0 := hn m
    · have q := rewards_independent hα hm (r := fun i => n m * r i)
        (fun i j h => mul_le_mul_of_nonneg_left (hr h) h0.le) (J := fun i => G i)
        (fun i z => n m * z.1 0) (fun i z => n m * z.1 2) (fun i z => site m (z.1 1))
        (fun i z => site m (z.1 3)) (fun i z => mul_lt_mul_of_pos_left (hG i z).1 h0)
        (fun i z => mul_le_mul_of_nonneg_left (hG i z).2.1 h0.le)
        fun i z => mul_le_mul_of_nonneg_left (hG i z).2.2 h0.le
      exact q.comp (fun i (v : G i → ℝ) z =>
        (v z - c * n m * (z.1 2 - z.1 0)) / n m ^ (1 / 3 : ℝ)) fun i =>
          centre_measurable c (n m) fun z : G i => z.1 2 - z.1 0
  have ext := ind.comp (fun i => fun (v : G i → ℝ) (z : J i) =>
    if h : good i z then v ⟨z, Finset.mem_filter.2 ⟨z.2, h⟩⟩ else 0) fun i => extend_measurable (J i)
  convert! ext using 1
  funext i ω z
  simp only [Function.comp]
  unfold value slab
  by_cases h : good i z
  · rw [dite_eq_left h, ite_eq_left h.2]
  · rw [dite_eq_right h]
    split
    · rename_i h'
      exact off _ _ _ _ _ (not_lt.1 fun l => h ⟨l, h'⟩)
    · rfl

end TetrominoDeposition.Goe
