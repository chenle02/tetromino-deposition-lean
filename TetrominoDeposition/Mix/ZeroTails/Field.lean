/-
Le Chen. Proof of `ZeroTails`, step 1: the clocks and the noise before a fixed time are independent
of those after it, as whole processes.
-/
module

public import TetrominoDeposition.Mix.BandPast
public import TetrominoDeposition.Mix.Frac.Grid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.ZeroTails

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- One process with independent increments, before and after s. -/
lemma past_process {V : Time → Ω → ℝ} (h : HasIndepIncrements V P) (hV : ∀ t, Measurable (V t))
    (s : Time) :
    IndepFun (fun ω u => V (min u s) ω - V 0 ω) (fun ω u => V (max u s) ω - V s ω) P := by
  refine IndepFun.process_indepFun_process (fun u => (hV _).sub (hV _))
    (fun u => (hV _).sub (hV _)) fun I J => ?_
  classical
  obtain ⟨σ,M,hσ,hT⟩ := Frac.exists_grid
    (({0,s} : Finset Time) ∪ (I.image (min · s) ∪ J.image (max · s)))
  obtain ⟨z,-,hz⟩ := hT 0 (by simp)
  obtain ⟨k,hkM,hk⟩ := hT s (by simp)
  have left (u : I) : ∃ j ≤ k, σ j = min (u : Time) s := by
    obtain ⟨j,-,hj⟩ := hT (min (u : Time) s) (by
      simp only [Finset.mem_union, Finset.mem_image]
      exact .inr (.inl ⟨u,u.2,rfl⟩))
    refine ⟨min j k,min_le_right _ _,?_⟩
    rw [hσ.map_min, hj, hk, min_assoc, min_self]
  have right (u : J) : ∃ j, k ≤ j ∧ j ≤ M ∧ σ j = max (u : Time) s := by
    obtain ⟨j,hjM,hj⟩ := hT (max (u : Time) s) (by
      simp only [Finset.mem_union, Finset.mem_image]
      exact .inr (.inr ⟨u,u.2,rfl⟩))
    refine ⟨max j k,le_max_right _ _,max_le hjM hkM,?_⟩
    rw [hσ.map_max, hj, hk, max_assoc, max_self]
  have h0 : σ 0 = 0 := le_antisymm ((hσ (Nat.zero_le z)).trans hz.le) bot_le
  choose a hak ha using left
  choose b hkb hbM hb using right
  let Y : ℕ → Ω → ℝ := fun i ω => V (σ (i+1)) ω - V (σ i) ω
  have hY : ∀ i, Measurable (Y i) := fun i => (hV _).sub (hV _)
  let S (A : Finset ℕ) (y : A → ℝ) (m : ℕ) : ℝ := ∑ i : A, if (i : ℕ) < m then y i else 0
  have hS (A : Finset ℕ) (m : ℕ) : Measurable fun y => S A y m := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_pi_apply i
    · exact measurable_const
  have sum (ω : Ω) (c d m : ℕ) (hc : c ≤ m) (hm : m ≤ d) :
      S (Finset.Ico c d) (fun i => Y i ω) m = V (σ m) ω - V (σ c) ω := by
    rw [← Finset.sum_Ico_sub (fun i => V (σ i) ω) hc]
    change (∑ i : Finset.Ico c d, (fun i => if i < m then Y i ω else 0) i) = _
    rw [Finset.sum_coe_sort (Finset.Ico c d) fun i => if i < m then Y i ω else 0,
      ← Finset.sum_filter]
    congr 1
    ext i; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  have h1 := ((h.nat hσ).indepFun_finset (Finset.Ico 0 k) (Finset.Ico k M)
    (Finset.Ico_disjoint_Ico_consecutive 0 k M) hY).comp
    (φ := fun y (u : I) => S _ y (a u)) (ψ := fun y (u : J) => S _ y (b u))
    (Measurable.of_eval fun u => hS _ _) (Measurable.of_eval fun u => hS _ _)
  refine h1.congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · funext u
    change S (Finset.Ico 0 k) (fun i => Y i ω) (a u) = _
    rw [sum ω 0 k (a u) (Nat.zero_le _) (hak u), ha, h0]
  · funext u
    change S (Finset.Ico k M) (fun i => Y i ω) (b u) = _
    rw [sum ω k M (b u) (hkb u) (hbM u), hb, hk]

/-- An independent family of such processes. -/
lemma past_processes {ι : Type*} [Countable ι] {V : ι → Time → Ω → ℝ}
    (hV : ∀ i t, Measurable (V i t)) (hi : iIndepFun (fun i ω t => V i t ω) P)
    (h : ∀ i, HasIndepIncrements (V i) P) (s : Time) :
    IndepFun (fun ω i u => V i (min u s) ω - V i 0 ω)
      (fun ω i u => V i (max u s) ω - V i s ω) P := by
  classical
  let Z : ι → Bool → Ω → Time → ℝ := fun i b ω u =>
    if b then V i (max u s) ω - V i s ω else V i (min u s) ω - V i 0 ω
  have hZ (i b) : Measurable (Z i b) := Measurable.of_eval fun u => by
    cases b
    · exact (hV _ _).sub (hV _ _)
    · exact (hV _ _).sub (hV _ _)
  have two (i) : iIndepFun (Z i) P := by
    have e0 : Z i false = fun ω u => V i (min u s) ω - V i 0 ω := by funext ω u; simp [Z]
    have e1 : Z i true = fun ω u => V i (max u s) ω - V i s ω := by funext ω u; simp [Z]
    exact pair_indep (e0 ▸ e1 ▸ past_process (h i) (hV i) s)
  have all : iIndepFun (fun (p : ι × Bool) ω => Z p.1 p.2 ω) P := by
    refine iIndepFun_uncurry' hZ ?_ two
    refine hi.comp (fun _ (v : Time → ℝ) (b : Bool) (u : Time) =>
      if b = true then v (max u s) - v s else v (min u s) - v 0) fun i => ?_
    refine Measurable.of_eval fun b => Measurable.of_eval fun u => ?_
    cases b
    · exact (measurable_pi_apply _).sub (measurable_pi_apply _)
    · exact (measurable_pi_apply _).sub (measurable_pi_apply _)
  have h2 : IndepFun (fun ω i => Z i false ω) (fun ω i => Z i true ω) P := by
    refine IndepFun.process_indepFun_process (fun i => hZ i false) (fun i => hZ i true)
      fun I J => ?_
    have h3 := all.indepFun_finset (I ×ˢ {false}) (J ×ˢ {true})
      (Finset.disjoint_left.mpr fun p h1 h2 => by
        have := (Finset.mem_product.mp h1).2; have := (Finset.mem_product.mp h2).2
        simp_all) fun p => hZ _ _
    exact h3.comp (φ := fun y (i : I) => y ⟨(i, false), by simp⟩)
      (ψ := fun y (i : J) => y ⟨(i, true), by simp⟩)
      (Measurable.of_eval fun i => measurable_pi_apply _)
      (Measurable.of_eval fun i => measurable_pi_apply _)
  simpa [Z] using h2

/-- The field of clocks and noise, as real processes. -/
abbrev Field := ℤ × Bool → Time → ℝ

variable {N : Ω → Counts} {W : Ω → Noise}

/-- What happens up to s. -/
def pastField (N : Ω → Counts) (W : Ω → Noise) (s : Time) (ω : Ω) : Field :=
  fun p u => joint N W p (min u s) ω - joint N W p 0 ω

/-- What happens after s. -/
def futureField (N : Ω → Counts) (W : Ω → Noise) (s : Time) (ω : Ω) : Field :=
  fun p u => joint N W p (max u s) ω - joint N W p s ω

omit [IsProbabilityMeasure P] in
lemma pastField_meas (h : StickyNoise P N W) (s : Time) : Measurable (pastField N W s) :=
  Measurable.of_eval fun p => Measurable.of_eval fun _ => (joint_meas h p _).sub (joint_meas h p _)

omit [IsProbabilityMeasure P] in
lemma futureField_meas (h : StickyNoise P N W) (s : Time) : Measurable (futureField N W s) :=
  Measurable.of_eval fun p => Measurable.of_eval fun _ => (joint_meas h p _).sub (joint_meas h p _)

/-- **Past and future are independent.** -/
theorem field_indep (h : StickyNoise P N W) (s : Time) :
    IndepFun (pastField N W s) (futureField N W s) P :=
  past_processes (joint_meas h) (joint_indep h) (joint_increments h) s

omit [MeasurableSpace Ω] in
/-- The past at t is read from the past at a later time s. -/
lemma past_of_past {t s : Time} (hts : t ≤ s) (ω : Ω) :
    pastField N W t ω = fun p u => pastField N W s ω p (min u t) := by
  funext p u
  simp only [pastField]
  rw [min_eq_left ((min_le_right u t).trans hts)]

omit [MeasurableSpace Ω] in
/-- The window (a,s] is read from the past at s. -/
lemma window_of_past {a s : Time} (has : a ≤ s) (ω : Ω) (p : ℤ × Bool) {u : Time} (hu : u ≤ s) :
    futureField N W a ω p u = pastField N W s ω p (max u a) - pastField N W s ω p a := by
  simp only [futureField, pastField]
  rw [min_eq_left (max_le hu has), min_eq_left has]
  ring

end TetrominoDeposition.Mix.ZeroTails
