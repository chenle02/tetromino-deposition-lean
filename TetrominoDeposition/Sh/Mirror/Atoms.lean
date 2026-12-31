/-
T:sh-order, P:sh-chord, K3. Poisson splitting by the full catalogue, one anchor at one time.
-/
module

public import TetrominoDeposition.Sh.Mirror.Target
public import TetrominoDeposition.Sh.Mirror.Tally
public import TetrominoDeposition.Cell.ClockMean

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Mirror

open Graphical Cell Landing

def rate (μ : Measure Mark) (t : Time) (g : Mark) : Time :=
  ⟨μ.real {g} * t, mul_nonneg measureReal_nonneg t.coe_nonneg⟩

lemma rate_val (μ : Measure Mark) (t : Time) (g : Mark) :
    (rate μ t g : ℝ) = μ.real {g} * t := rfl

def atom (μ : Measure Mark) (t : Time) (z : Hist) : ℝ :=
  ∏ g, (poissonMeasure (rate μ t g)).real {z g}

lemma poisson_succ (t : Time) (k : ℕ) :
    ((k+1 : ℕ) : ℝ) * (poissonMeasure t).real {k+1} =
      t * (poissonMeasure t).real {k} := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal, measureReal_def]
    using congrArg ENNReal.toReal (size_mass t k)

lemma atom_zero (μ : Measure Mark) [IsProbabilityMeasure μ] (t : Time) :
    atom μ t 0 = (poissonMeasure t).real {0} := by
  have h : ∑ g : Mark, μ.real {g} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  simp only [atom, Pi.zero_apply, poissonMeasure_real_singleton, rate_val]
  simp [← Real.exp_sum, ← Finset.sum_mul, h]

/-- Removing the last launch of type g in the Poisson product. -/
lemma atom_remove (μ : Measure Mark) (t : Time) (z : Hist) (g : Mark) (hg : 0 < z g) :
    (z g : ℝ) * atom μ t z = (μ.real {g} * t) * atom μ t (z - unitVec g) := by
  have h : ∏ j ∈ Finset.univ.erase g, (poissonMeasure (rate μ t j)).real {(z - unitVec g) j} =
      ∏ j ∈ Finset.univ.erase g, (poissonMeasure (rate μ t j)).real {z j} := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [unitVec, Ne.symm (Finset.mem_erase.mp hj).1]
  unfold atom
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ g),
    ← Finset.mul_prod_erase _ (fun j => (poissonMeasure (rate μ t j)).real {(z - unitVec g) j})
      (Finset.mem_univ g), h, ← mul_assoc, ← mul_assoc]
  congr 1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  simpa only [Pi.sub_apply, unitVec, ite_true, rate_val, hk, Nat.succ_sub_one, Nat.succ_eq_add_one]
    using poisson_succ (rate μ t g) k

lemma sub_total (z : Hist) (g : Mark) (hg : 0 < z g) :
    (∑ j, (z - unitVec g) j) + 1 = ∑ j, z j := by
  have h : ∑ j, unitVec g j = 1 := by simp [unitVec]
  rw [← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel ?_
  by_cases hj : g = j
  · subst j
    simpa [unitVec] using (show 1 ≤ z g from hg)
  simp [unitVec, hj]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℕ → Mark} {μ : Measure Mark} [IsProbabilityMeasure μ]

/-- The product formula by induction on the total. Weight the two sides
by the total, then use the one-dimensional size identity in each bin. -/
lemma mixture (hm : Measurable X) (hi : iIndepFun (fun i ω => X ω i) P)
    (hl : ∀ i, HasLaw (fun ω => X ω i) μ P) (t : Time) (k : ℕ) (z : Hist)
    (hz : ∑ g, z g = k) :
    (poissonMeasure t).real {k} * P.real {ω | tallyAt (X ω) k = z} = atom μ t z := by
  induction k generalizing z with
  | zero =>
    have he : z = 0 := funext fun g => Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => Nat.zero_le (z i)) |>.mp hz g (Finset.mem_univ _)
    subst z
    simp [tallyAt, atom_zero, probReal_univ]
  | succ k ih =>
    have hsum : (∑ g, (z g : ℝ)) = ((k+1 : ℕ) : ℝ) := by exact_mod_cast hz
    apply mul_left_cancel₀ (show ((k+1 : ℕ) : ℝ) ≠ 0 by positivity)
    rw [← mul_assoc, poisson_succ, tally_step hm hi hl, Finset.mul_sum,
      ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : 0 < z g
    · rw [ite_eq_left hg, atom_remove μ t z g hg,
        ← ih _ (Nat.succ.inj ((sub_total z g hg).trans hz))]
      ring
    · rw [ite_eq_right hg, Nat.eq_zero_of_not_pos hg, Nat.cast_zero, zero_mul, mul_zero]

variable {N : Ω → Counts} {B : Ω → Marks}

/-- All 40 split counts at a fixed anchor are jointly independent Poisson. -/
lemma row_law (h : Inputs μ P N B) (a : ℤ) (t : Time) :
    P.map (fun ω g => count (N ω) (B ω) a g t) =
      Measure.pi (fun g => poissonMeasure (rate μ t g)) := by
  let T := fun ω i => B ω (a,i)
  have mt : Measurable T := Measurable.of_eval fun _ => h.2.1.eval
  have it : iIndepFun (fun i ω => T ω i) P :=
    h.2.2.2.1.precomp (g := Prod.mk a) (fun _ _ he => (Prod.mk.inj he).2)
  have mi : IndepFun (fun ω => N ω a t) T P :=
    h.2.2.1.comp (show Measurable (fun n : Counts => n a t) from measurable_id.eval.eval)
      (show Measurable (fun b : Marks => fun i : ℕ => b (a,i)) from
        Measurable.of_eval fun _ => measurable_id.eval)
  have mh : Measurable (fun ω g => count (N ω) (B ω) a g t) :=
    Measurable.of_eval fun g => (count_meas _ g _).comp (h.1.1.prodMk h.2.1)
  have mn : Measurable (fun ω => N ω a t) := h.1.1.eval.eval
  refine Measure.ext_of_singleton fun z => ?_
  let k := ∑ g, z g
  have e : (fun ω g => count (N ω) (B ω) a g t) ⁻¹' {z} =
      ((fun ω => N ω a t) ⁻¹' {k}) ∩ (T ⁻¹' ((fun b => tallyAt b k) ⁻¹' {z})) := by
    ext ω
    change (fun g => count (N ω) (B ω) a g t) = z ↔ N ω a t = k ∧ tallyAt (T ω) k = z
    simp only [count_eq]
    change tallyAt (T ω) (N ω a t) = z ↔ _
    constructor
    · intro hz
      have he : N ω a t = k := (tally_total (T ω) _).symm.trans (hz ▸ rfl)
      exact ⟨he, he ▸ hz⟩
    · rintro ⟨he, hz⟩
      rwa [he]
  rw [Measure.map_apply mh (measurableSet_singleton _), e,
    mi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (tally_meas k
      (measurableSet_singleton z)), ← Measure.map_apply mn (measurableSet_singleton _),
    total_law h.1]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) (measure_ne_top _ _)).mp
  rw [Measure.pi_singleton, ENNReal.toReal_prod, ENNReal.toReal_mul]
  exact mixture mt it (fun i => h.2.2.2.2 (a,i)) t k z rfl

end TetrominoDeposition.Sh.Mirror
