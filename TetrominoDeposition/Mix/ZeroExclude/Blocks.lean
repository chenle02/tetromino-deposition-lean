/-
Le Chen. From `ZeroStationary` to `ZeroExclusion`, step 3a: the clocks and the noise of one site
over one time step are a cell. All cells are independent, and so are the time steps.
-/
module

public import TetrominoDeposition.Mix.ZeroTails.Reach

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroExclude

open Graphical ZeroTails

section Order

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- If each m n is independent of a past F n that contains the earlier ones, all are
independent. -/
lemma iIndep_past {m F : ℕ → MeasurableSpace Ω} (h : ∀ j n, j < n → m j ≤ F n)
    (hi : ∀ n, Indep (m n) (F n) P) : iIndep m P := by
  rw [iIndep_iff]
  intro K
  induction K using Finset.induction_on_max with
  | empty => intro f _; simp
  | insert n K hn ih =>
    intro f hf
    have hnK : n ∉ K := fun h => lt_irrefl _ (hn n h)
    have hK : MeasurableSet[F n] (⋂ i ∈ K, f i) := by
      refine @Finset.measurableSet_biInter _ _ (F n) _ K fun i hiK => ?_
      exact h i n (hn i hiK) _ (hf i (Finset.mem_insert_of_mem hiK))
    rw [Finset.set_biInter_insert, Finset.prod_insert hnK,
      (Indep_iff _ _ _).mp (hi n) _ _ (hf n (Finset.mem_insert_self _ _)) hK,
      ih fun i hiK => hf i (Finset.mem_insert_of_mem hiK)]

end Order

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {τ : ℕ → Time}

/-- The clocks or the noise of one site over (a,t]. -/
def cell (N : Ω → Counts) (W : Ω → Noise) (a t : Time) (p : ℤ × Bool) (ω : Ω) : Time → ℝ :=
  fun u => joint N W p (max (min u t) a) ω - joint N W p a ω

omit [IsProbabilityMeasure P] in
lemma cell_meas (h : StickyNoise P N W) (a t : Time) (p : ℤ × Bool) :
    Measurable (cell N W a t p) :=
  Measurable.of_eval fun _ => (joint_meas h p _).sub (joint_meas h p _)

/-- The cells of one site are independent over the time steps. -/
lemma cell_steps (h : StickyNoise P N W) (hτ : Monotone τ) (p : ℤ × Bool) :
    iIndepFun (fun j ω => cell N W (τ j) (τ (j+1)) p ω) P := by
  let past (s : Time) : Ω → Time → ℝ := fun ω u => joint N W p (min u s) ω - joint N W p 0 ω
  let futu (s : Time) : Ω → Time → ℝ := fun ω u => joint N W p (max u s) ω - joint N W p s ω
  have key (s : Time) : IndepFun (past s) (futu s) P :=
    past_process (joint_increments h p) (joint_meas h p) s
  have ev (u : Time) : Measurable fun v : Time → ℝ => v u := measurable_pi_apply u
  refine iIndep_past
    (m := fun j => MeasurableSpace.comap (cell N W (τ j) (τ (j+1)) p) inferInstance)
    (F := fun n => MeasurableSpace.comap (past (τ n)) inferInstance) (fun j n hjn => ?_)
    fun n => ?_
  · have e : cell N W (τ j) (τ (j+1)) p =
        (fun (v : Time → ℝ) u => v (max (min u (τ (j+1))) (τ j)) - v (τ j)) ∘ past (τ n) := by
      funext ω u
      have h₁ : τ (j+1) ≤ τ n := hτ hjn
      have h₂ : τ j ≤ τ n := hτ hjn.le
      simp only [comp_apply, past, cell]
      rw [min_eq_left (max_le ((min_le_right _ _).trans h₁) h₂), min_eq_left h₂]
      ring
    rw [e]
    exact measurable_iff_comap_le.mp ((Measurable.of_eval fun u => (ev _).sub (ev _)).comp
      (comap_measurable (past (τ n))))
  · have e : cell N W (τ n) (τ (n+1)) p =
        (fun (v : Time → ℝ) u => v (min u (τ (n+1)))) ∘ futu (τ n) := by
      funext ω u
      simp only [comp_apply, futu, cell]
    have := ((key (τ n)).symm.comp (φ := fun (v : Time → ℝ) u => v (min u (τ (n+1))))
      (Measurable.of_eval fun u => ev _) measurable_id)
    rw [e]
    exact this

/-- **All cells are independent.** -/
theorem cell_indep (h : StickyNoise P N W) (hτ : Monotone τ) :
    iIndepFun (fun (k : (ℤ × Bool) × ℕ) ω => cell N W (τ k.2) (τ (k.2+1)) k.1 ω) P := by
  refine iIndepFun_uncurry' (X := fun p j ω => cell N W (τ j) (τ (j+1)) p ω)
    (fun p j => cell_meas h _ _ p) ?_ fun p => cell_steps h hτ p
  exact (joint_indep h).comp (fun _ (v : Time → ℝ) j u => v (max (min u (τ (j+1))) (τ j)) - v (τ j))
    fun _ => Measurable.of_eval fun j => Measurable.of_eval fun u =>
      (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- All cells over one time step. -/
def slab (N : Ω → Counts) (W : Ω → Noise) (a t : Time) (ω : Ω) : Field := fun p => cell N W a t p ω

omit [MeasurableSpace Ω] in
lemma slab_future (a t : Time) : Measurable[Future N W a] (slab N W a t) := by
  have e : slab N W a t = (fun (V : Field) p u => V p (min u t)) ∘ futureField N W a := rfl
  rw [e]
  exact (Measurable.of_eval fun p => Measurable.of_eval fun u =>
    (measurable_pi_apply _).comp (measurable_pi_apply p)).comp (comap_measurable _)

omit [MeasurableSpace Ω] in
lemma slab_past {a t s : Time} (hat : a ≤ t) (hts : t ≤ s) :
    Measurable[Past N W s] (slab N W a t) := by
  have e : slab N W a t = pick (fun u => max (min u t) a) a ∘ pastField N W s := by
    funext ω p u
    exact window_of_past (hat.trans hts) ω p ((min_le_right u t).trans hts)
  rw [e]
  exact (pick_meas _ a).comp (comap_measurable _)

/-- **The time steps are independent.** -/
theorem slab_indep (h : StickyNoise P N W) (hτ : Monotone τ) :
    iIndep (fun j => MeasurableSpace.comap (slab N W (τ j) (τ (j+1))) inferInstance) P := by
  refine iIndep_past (F := fun n => Past N W (τ n)) (fun j n hjn => ?_) fun n => ?_
  · exact measurable_iff_comap_le.mp (slab_past (hτ (Nat.le_succ j)) (hτ hjn))
  · exact indep_of_indep_of_le_left (field_indep h (τ n)).symm
      (measurable_iff_comap_le.mp (slab_future _ _))

/-- The event `reach` as a set of fields. -/
def reachSet (t : Time) (y x : ℤ) (c : ℝ) : Set Field :=
  ⋃ K₀ : ℕ, ⋂ K : ℕ, ⋂ _ : K₀ ≤ K, {V | c + K < pastRead 0 (spike x K) t V y}

lemma reachSet_meas (t : Time) (y x : ℤ) (c : ℝ) : MeasurableSet (reachSet t y x c) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const ((measurable_pi_apply y).comp (pastRead_meas 0 _ t))

omit [MeasurableSpace Ω] in
/-- Paths over (a,t] are read from the cells over (a,t]. -/
lemma reach_slab (a t : Time) (y x : ℤ) (c : ℝ) :
    reach N W a t y x c = slab N W a t ⁻¹' reachSet t y x c := by
  simp only [reach, reachSet, preimage_iUnion, preimage_iInter]
  rfl

end TetrominoDeposition.Mix.ZeroExclude
