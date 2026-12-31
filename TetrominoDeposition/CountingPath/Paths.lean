/-
Take the infimum of observations strictly to the right on a countable
dense set. This gives regular paths on every input. The Poisson estimate
below proves agreement with the coordinate process at each fixed time.
-/
module

public import TetrominoDeposition.CountingPath.Increments
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.CountingPath

def d := TopologicalSpace.denseSeq ℝ≥0

lemma sample_between {s t : ℝ≥0} (h : s < t) : ∃ k, s < d k ∧ d k < t := by
  have hd : Dense (range d) := TopologicalSpace.denseRange_denseSeq _
  obtain ⟨_, ⟨k, rfl⟩, hst⟩ := hd.exists_between h
  exact ⟨k, hst⟩

def path (x : Record) (t : ℝ≥0) := ⨅ k : {j // t < d j}, x (d k)

lemma path_measurable : Measurable path :=
  Measurable.of_eval fun t => Measurable.iInf
    (f := fun k : {j // t < d j} => fun x : Record => x (d k)) fun _ => measurable_pi_apply _

lemma path_le (x : Record) {t : ℝ≥0} {k : ℕ} (h : t < d k) : path x t ≤ x (d k) :=
  Nat.sInf_le (s := range (fun k : {j // t < d j} => x (d k))) ⟨⟨k, h⟩, rfl⟩

lemma path_attained (x : Record) (t : ℝ≥0) : ∃ k, t < d k ∧ x (d k) = path x t := by
  obtain ⟨u, hu⟩ := exists_gt t
  obtain ⟨k, hk, _⟩ := sample_between hu
  have : Nonempty {j // t < d j} := ⟨⟨k, hk⟩⟩
  obtain ⟨j, hj⟩ := Nat.sInf_mem (range_nonempty (fun k : {j // t < d j} => x (d k)))
  exact ⟨j, j.property, hj⟩

lemma path_mono (x : Record) : Monotone (path x) := by
  intro s t h
  obtain ⟨k, hk, he⟩ := path_attained x t
  exact (path_le x (h.trans_lt hk)).trans_eq he

theorem path_cadlag (x : Record) : IsCadlag (path x) := by
  refine ⟨fun t => ?_, fun t => ⟨_, (path_mono x).tendsto_leftLim t⟩⟩
  obtain ⟨k, hk, he⟩ := path_attained x t
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hk] with u hu
  exact ((path_mono x) hu.1.le).antisymm ((path_le x hu.2).trans_eq he)

/-- Different jump times give different values, all bounded by the final count. -/
theorem finite_jumps {f : Record} (hf : Monotone f) (T : ℝ≥0) :
    {t | 0 < t ∧ t ≤ T ∧ leftLim f t < f t}.Finite := by
  refine Finite.of_injOn (f := f) (fun _ ht => hf ht.2.1) ?_ (finite_Iic (f T))
  intro s hs t ht he
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim ((lt_of_le_of_lt (hf.le_leftLim h) ht.2.2).ne he)
  · exact h
  · exact False.elim ((lt_of_le_of_lt (hf.le_leftLim h) hs.2.2).ne he.symm)

lemma nonzero_bound (r : ℝ≥0) : (poissonMeasure r).real {n | n ≠ 0} ≤ (r : ℝ) := by
  change (poissonMeasure r).real ({0} : Set ℕ)ᶜ ≤ _
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _), poissonMeasure_real_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith [Real.add_one_le_exp (-(r : ℝ))]

/-- If a count from the right exceeds the coordinate value at t, every sample
just after t has a nonzero increment. These probabilities are arbitrarily small. -/
lemma path_ae_le (t : ℝ≥0) : ∀ᵐ x ∂raw, path x t ≤ x t := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  apply le_of_not_gt
  intro hp
  let ε : ℝ≥0 := ⟨_, hp.le⟩
  have hε : 0 < ε := hp
  obtain ⟨k, hk, hk'⟩ := sample_between (lt_add_of_pos_right t hε)
  have hsub : {x : Record | ¬path x t ≤ x t} ⊆ {x | x (d k) - x t ≠ 0} := by
    intro x hx
    exact (Nat.sub_pos_of_lt ((lt_of_not_ge hx).trans_le (path_le x hk))).ne'
  have h := measureReal_mono (μ := raw) hsub
  rw [(raw_increment hk.le).measureReal_eq (p := fun n => n ≠ 0)
    (to_countable _).measurableSet] at h
  have small : d k - t < ε := (tsub_lt_iff_left hk.le).mpr hk'
  exact (not_lt_of_ge (h.trans (nonzero_bound _))) (NNReal.coe_lt_coe.mpr small)

lemma path_eq (t : ℝ≥0) : (fun x => path x t) =ᵐ[raw] fun x => x t := by
  have h : ∀ᵐ x ∂raw, ∀ k : {j // t < d j}, x t ≤ x (d k) :=
    ae_all_iff.mpr fun k => raw_le k.property.le
  filter_upwards [h, path_ae_le t] with x hx hl
  obtain ⟨k, hk, he⟩ := path_attained x t
  exact hl.antisymm ((hx ⟨k, hk⟩).trans_eq he)

theorem path_increment {s t : ℝ≥0} (h : s ≤ t) :
    HasLaw (fun x => path x t - path x s) (poissonMeasure (t - s)) raw := by
  apply (raw_increment h).congr
  filter_upwards [path_eq t, path_eq s] with x ht hs
  exact congrArg₂ (· - ·) ht hs

theorem path_independent : HasIndepIncrements (fun t x => path x t) raw := by
  intro n t ht
  refine iIndepFun.congr ?_ (raw_independent n t ht)
  intro i
  filter_upwards [path_eq (t i.succ), path_eq (t i.castSucc)] with x hu hv
  exact congrArg₂ (· - ·) hu.symm hv.symm

end TetrominoDeposition.CountingPath
