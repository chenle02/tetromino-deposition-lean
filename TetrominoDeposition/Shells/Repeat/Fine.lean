/-
Le Chen. Proof. On a fine mesh no cell holds two launches, and the states of the cells
are independent. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Repeat.Step
public import TetrominoDeposition.Shells.Interior.GridExact
public import TetrominoDeposition.Shells.Interior.GridLaw
public import TetrominoDeposition.Shells.Interior.CertFinite
public import TetrominoDeposition.Shells.Interior.CertGap
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter Topology

namespace TetrominoDeposition.Shells.Repeat

open Cell (AxisZ Tag stored)
open Graphical (Counts)
open Interior (GridCoord grid gridEdge gridCount GridQuiet GridExact grid_cell grid_meas
  gridCount_meas gridEdge_step gridEdge_mono grid_near certGap_fine cert_launch_finite)

variable {X : AxisZ} {a b l r : ℝ} {n : ℕ} {J : Finset ℤ}

/-- The clocks of colour z ring between l and r, read from the counts. -/
def Hit (X : AxisZ) (z : Tag) (l r : ℝ) : Prop :=
  0 < gridCount X.1 z l r + gridCount X.2 z (-r) (-l)

lemma hit_meas (z : Tag) (l r : ℝ) : MeasurableSet {X | Hit X z l r} :=
  measurableSet_lt measurable_const
    (((gridCount_meas z l r).comp measurable_fst).add ((gridCount_meas z (-r) (-l)).comp measurable_snd))

lemma hit_iff (hX : RegularAxis X) {z : Tag} (hlr : l ≤ r) (hl : ¬ Launch X l z)
    (hr : ¬ Launch X r z) : Hit X z l r ↔ ∃ t ∈ Ioo l r, Launch X t z := by
  obtain ⟨n, m, b, c, hn, hm, rfl⟩ := hX
  exact grid_cell ⟨n, b, hn, rfl⟩ ⟨m, c, hm, rfl⟩ hlr hl hr

/-- A rational time separates two launches in one cell. -/
def Crowded (a b : ℝ) (n : ℕ) (J : Finset ℤ) : Set AxisZ :=
  ⋃ i : Fin n, ⋃ q : ℚ, ⋃ z : ↥J × Bool, ⋃ z' : ↥J × Bool,
    {X | (gridEdge a b n i < q ∧ (q:ℝ) < gridEdge a b n (i.val+1)) ∧
      Hit X (z.1.1,z.2) (gridEdge a b n i) q ∧ Hit X (z'.1.1,z'.2) q (gridEdge a b n (i.val+1))}

lemma crowded_meas (a b : ℝ) (n : ℕ) (J : Finset ℤ) : MeasurableSet (Crowded a b n J) := by
  refine .iUnion fun i => .iUnion fun q => .iUnion fun z => .iUnion fun z' => ?_
  exact (MeasurableSet.const _).inter ((hit_meas _ _ _).inter (hit_meas _ _ _))

/-- No launch at the faces of the meshes or at a rational time. -/
def Quiet (a b : ℝ) (X : AxisZ) : Prop :=
  (∀ n, GridQuiet a b n X) ∧ ∀ q : ℚ, ∀ z, ¬ Launch X q z

lemma sparse_of (hX : RegularAxis X) (hq : Quiet a b X) (h : X ∉ Crowded a b n J)
    {i : ℕ} (hi : i < n) :
    Sparse X (gridEdge a b n i) (gridEdge a b n (i+1)) (J : Set ℤ) := by
  have key : ∀ u ∈ Ioo (gridEdge a b n i) (gridEdge a b n (i+1)),
      ∀ u' ∈ Ioo (gridEdge a b n i) (gridEdge a b n (i+1)), ∀ z z' : Tag, z.1 ∈ J → z'.1 ∈ J →
      Launch X u z → Launch X u' z' → ¬ u < u' := by
    intro u hu u' hu' z z' hz hz' h1 h2 hlt
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn hlt
    refine h (mem_iUnion.2 ⟨⟨i,hi⟩, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨(⟨z.1,hz⟩,z.2),
      mem_iUnion.2 ⟨(⟨z'.1,hz'⟩,z'.2), ⟨hu.1.trans q1, q2.trans hu'.2⟩, ?_, ?_⟩⟩⟩⟩)
    · exact (hit_iff hX (hu.1.trans q1).le (hq.1 _ _ _) (hq.2 _ _)).2 ⟨u, ⟨hu.1, q1⟩, h1⟩
    · exact (hit_iff hX (q2.trans hu'.2).le (hq.2 _ _) (hq.1 _ _ _)).2 ⟨u', ⟨q2, hu'.2⟩, h2⟩
  intro u hu u' hu' z z' hz hz' h1 h2
  rcases lt_trichotomy u u' with h3 | h3 | h3
  · exact (key u hu u' hu' z z' hz hz' h1 h2 h3).elim
  · exact h3
  · exact (key u' hu' u hu z' z hz' hz h2 h1 h3).elim

lemma eventually_sparse (hab : a < b) (hX : RegularAxis X) (hq : Quiet a b X) (J : Finset ℤ) :
    ∀ᶠ n : ℕ in atTop, X ∉ Crowded a b n J := by
  let S : Set ℝ := ⋃ c : ↥J × Bool, {t ∈ Icc a b | Launch X t (c.1.1,c.2)}
  have hS : S.Finite := finite_iUnion fun c => cert_launch_finite hX _
  filter_upwards [certGap_fine hS a b] with n hn hC
  simp only [Crowded, mem_iUnion] at hC
  obtain ⟨i, q, z, z', ⟨q1, q2⟩, h1, h2⟩ := hC
  obtain ⟨t, ht, l1⟩ := (hit_iff hX q1.le (hq.1 _ _ _) (hq.2 _ _)).1 h1
  obtain ⟨u, hu, l2⟩ := (hit_iff hX q2.le (hq.2 _ _) (hq.1 _ _ _)).1 h2
  have t1 := (grid_near hab i ⟨ht.1, ht.2.trans q2⟩).1
  have u1 := (grid_near hab i ⟨q1.trans hu.1, hu.2⟩).1
  have k := hn t (mem_iUnion.2 ⟨z, t1, l1⟩) u (mem_iUnion.2 ⟨z', u1, l2⟩) (ht.2.trans hu.1)
  have e := gridEdge_step a b n i
  linarith [ht.1, hu.2, ht.2, hu.1]

theorem crowded_small {Ω : Type*} [MeasurableSpace Ω] {M : Measure Ω} [IsFiniteMeasure M]
    {f : Ω → AxisZ} (hf : Measurable f) (hab : a < b)
    (h : ∀ᵐ ω ∂M, RegularAxis (f ω) ∧ Quiet a b (f ω)) (J : Finset ℤ) :
    Tendsto (fun n => M (f ⁻¹' Crowded a b n J)) atTop (𝓝 0) := by
  have k := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := M) (A := ∅)
    (As := fun n => f ⁻¹' Crowded a b n J) atTop .empty (fun n => hf (crowded_meas a b n J)) (by
      filter_upwards [h] with ω hω
      filter_upwards [eventually_sparse hab hω.1 hω.2 J] with n hn
      exact ⟨fun h => (hn h).elim, fun h => h.elim⟩)
  simpa using k

section clocks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval}

/-- Almost surely no launch at a rational time. -/
lemma rational_quiet (h : MarkedClocks α P N B) :
    ∀ᵐ w ∂P.prod P, ∀ q : ℚ, ∀ z, ¬ Launch (stored N B w.1,stored N B w.2) q z := by
  refine ae_all_iff.2 fun q => ?_
  have hq := Selected.half_quiet_ae h (|(q:ℝ)|).toNNReal
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hq,
    Measure.quasiMeasurePreserving_snd.ae hq] with w hx hy z
  by_cases hp : 0 < (q:ℝ)
  · simpa only [Launch, ite_eq_left hp, Selected.HalfJump] using hx z
  · simpa only [Launch, ite_eq_right hp, Selected.HalfJump] using hy z

end clocks

/-- The state of a cell, from its two bits. -/
def look (s : Bool → Bool) : Fin 3 := if s true then 2 else if s false then 1 else 0

def state (a b : ℝ) (n : ℕ) (J : Finset ℤ) (X : AxisZ) (c : Fin n × ↥J) : Fin 3 :=
  look fun e => grid a b n J X (c.1,c.2,e)

lemma state_reads (h : GridExact a b n J X) (c : Fin n × ↥J) :
    Reads X (gridEdge a b n c.1) (gridEdge a b n (c.1.val+1)) c.2 (state a b n J X c) := by
  have h1 := h (c.1,c.2,true)
  have h0 := h (c.1,c.2,false)
  simp only at h1 h0
  unfold Reads state look
  constructor
  · constructor
    · intro hn
      by_cases k1 : grid a b n J X (c.1,c.2,true) = true
      · obtain ⟨u, hu, hl⟩ := h1.1 k1; exact ⟨u, hu, true, hl⟩
      by_cases k0 : grid a b n J X (c.1,c.2,false) = true
      · obtain ⟨u, hu, hl⟩ := h0.1 k0; exact ⟨u, hu, false, hl⟩
      · simp [k1, k0] at hn
    · rintro ⟨u, hu, e, hl⟩
      cases e
      · have k0 := h0.2 ⟨u, hu, hl⟩
        by_cases k1 : grid a b n J X (c.1,c.2,true) = true <;> simp [k1, k0]
      · simp [h1.2 ⟨u, hu, hl⟩]
  · rw [← h1]
    by_cases k1 : grid a b n J X (c.1,c.2,true) = true
    · simp [k1]
    · by_cases k0 : grid a b n J X (c.1,c.2,false) = true <;> simp [k1, k0]

lemma state_meas (a b : ℝ) (n : ℕ) (J : Finset ℤ) : Measurable (state a b n J) :=
  Measurable.of_eval fun c => (measurable_of_countable look).comp
    (Measurable.of_eval fun e => (grid_meas a b n J).eval (a := (c.1,c.2,e)))

/-- The states of the cells are independent. -/
theorem state_law {μ : Measure AxisZ} [IsProbabilityMeasure μ]
    (hl : μ.map (grid a b n J) = Measure.pi fun c => μ.map fun X => grid a b n J X c) :
    ∃ ν : Fin n × ↥J → Measure (Fin 3), (∀ i, IsProbabilityMeasure (ν i)) ∧
      μ.map (state a b n J) = Measure.pi ν := by
  have mg := grid_meas a b n J
  have me : ∀ c, Measurable fun X => grid a b n J X c := fun c => mg.eval
  have hi : iIndepFun (fun c X => grid a b n J X c) μ :=
    (iIndepFun_iff_map_fun_eq_pi_map fun c => (me c).aemeasurable).2 hl
  let g : (Fin n × ↥J) × Bool → GridCoord n J := fun d => (d.1.1,d.1.2,d.2)
  have hg : g.Injective := by
    rintro ⟨⟨i,y⟩,e⟩ ⟨⟨i',y'⟩,e'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  have h2 := (hi.precomp hg).map_fun_eq_pi_map fun d => (me (g d)).aemeasurable
  let ν' : Fin n × ↥J → Bool → Measure Bool := fun i e => μ.map fun X => grid a b n J X (i.1,i.2,e)
  have hp : ∀ i e, IsProbabilityMeasure (ν' i e) := fun i e =>
    (Measure.isProbabilityMeasure_map_iff (me _).aemeasurable).2 inferInstance
  have ml : Measurable look := measurable_of_countable _
  refine ⟨fun i => (Measure.infinitePi (ν' i)).map look, fun i =>
    (Measure.isProbabilityMeasure_map_iff ml.aemeasurable).2 inferInstance, ?_⟩
  have mk : Measurable fun (x : Fin n × ↥J → Bool → Bool) i => look (x i) :=
    Measurable.of_eval fun i => ml.comp (measurable_pi_apply i)
  have h3 : μ.map (state a b n J) =
      ((μ.map fun X d => grid a b n J X (g d)).map
        (MeasurableEquiv.curry (Fin n × ↥J) Bool Bool)).map (fun x i => look (x i)) := by
    rw [Measure.map_map (MeasurableEquiv.measurable _) (Measurable.of_eval fun d => me (g d)),
      Measure.map_map mk
        ((MeasurableEquiv.measurable _).comp (Measurable.of_eval fun d => me (g d)))]
    rfl
  have h4 : (Measure.pi fun d => μ.map fun X => grid a b n J X (g d)) =
      Measure.infinitePi fun p : (Fin n × ↥J) × Bool => ν' p.1 p.2 :=
    (Measure.infinitePi_eq_pi (μ := fun p : (Fin n × ↥J) × Bool => ν' p.1 p.2)).symm
  rw [h3, h2, h4, Measure.infinitePi_map_curry, Measure.infinitePi_map_pi _ fun _ => ml,
    Measure.infinitePi_eq_pi]

end TetrominoDeposition.Shells.Repeat
