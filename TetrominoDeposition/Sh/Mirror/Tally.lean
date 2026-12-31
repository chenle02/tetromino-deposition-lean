/-
T:sh-order, P:sh-chord, K3. Prefix counts on an independent mark tape.
-/
module

public import TetrominoDeposition.Sh.Mirror.Target
public import TetrominoDeposition.Cell.SiteRows

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Mirror

open Graphical Cell Landing

abbrev Hist := Mark → ℕ

def unitVec (g : Mark) : Hist := fun j => if g = j then 1 else 0

def tallyAt (b : ℕ → Mark) (k : ℕ) : Hist :=
  ∑ i ∈ Finset.range k, unitVec (b i)

lemma tally_succ (b : ℕ → Mark) (k : ℕ) :
    tallyAt b (k+1) = tallyAt b k + unitVec (b k) := Finset.sum_range_succ _ _

lemma tally_total (b : ℕ → Mark) (k : ℕ) : ∑ g, tallyAt b k g = k := by
  simp only [tallyAt, Finset.sum_apply, unitVec]
  rw [Finset.sum_comm]
  simp

lemma count_eq (n : Counts) (b : Marks) (a : ℤ) (t : Time) (g : Mark) :
    count n b a g t = tallyAt (fun i => b (a,i)) (n a t) g := by
  simp [count, tallyAt, Finset.sum_apply, unitVec, Finset.sum_boole]

lemma count_total (n : Counts) (b : Marks) (a : ℤ) (t : Time) :
    ∑ g, count n b a g t = n a t := by
  simp only [count_eq, tally_total]

lemma tally_meas (k : ℕ) : Measurable (fun b => tallyAt b k) := by
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_of_countable unitVec).comp (measurable_pi_apply i)

lemma random_meas : Measurable (fun x : ℕ × (ℕ → Mark) => tallyAt x.2 x.1) :=
  measurable_from_prod_countable_right tally_meas

lemma count_meas (a : ℤ) (g : Mark) (t : Time) :
    Measurable (fun x : Counts × Marks => count x.1 x.2 a g t) := by
  simp only [count_eq]
  have m : Measurable (fun x : Counts × Marks => (x.1 a t, fun i : ℕ => x.2 (a,i))) :=
    measurable_fst.eval.eval.prodMk (Measurable.of_eval fun _ => measurable_snd.eval)
  exact (random_meas.comp m).eval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℕ → Mark} {μ : Measure Mark}

omit [IsProbabilityMeasure P] in
lemma last_indep (hm : Measurable X) (hi : iIndepFun (fun i ω => X ω i) P) (k : ℕ) :
    IndepFun (fun ω => tallyAt (X ω) k) (fun ω => X ω k) P := by
  let S := Finset.range k
  let f (x : S → Mark) := ∑ j : S, unitVec (x j)
  have h := (hi.indepFun_finset S {k} (Finset.disjoint_singleton_right.mpr
    (show k ∉ Finset.range k by simp)) (fun _ => hm.eval)).comp
      (measurable_of_countable f) (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩)
  have e : (fun ω => tallyAt (X ω) k) = f ∘ (fun ω (i : S) => X ω i) := by
    funext ω
    exact (Finset.sum_attach S (fun i => unitVec (X ω i))).symm.trans (by simp [f])
  rw [e]
  exact h

/-- Split a prescribed histogram by the last mark. No division by mark masses. -/
lemma tally_step (hm : Measurable X) (hi : iIndepFun (fun i ω => X ω i) P)
    (hl : ∀ i, HasLaw (fun ω => X ω i) μ P) (k : ℕ) (z : Hist) :
    P.real {ω | tallyAt (X ω) (k+1) = z} =
      ∑ g, if 0 < z g then P.real {ω | tallyAt (X ω) k = z - unitVec g} *
        μ.real {g} else 0 := by
  let D (g : Mark) := {ω | tallyAt (X ω) (k+1) = z} ∩ {ω | X ω k = g}
  have eq : {ω | tallyAt (X ω) (k+1) = z} = ⋃ g, D g := by
    ext ω
    simp [D]
  rw [eq, measureReal_iUnion_fintype]
  · refine Finset.sum_congr rfl fun g _ => ?_
    split
    · rename_i hpos
      have he : D g = {ω | tallyAt (X ω) k = z - unitVec g} ∩ {ω | X ω k = g} := by
        ext ω
        simp only [D, mem_inter_iff, mem_ofPred_eq, tally_succ]
        by_cases hx : X ω k = g
        · have hle : unitVec g ≤ z := by
            intro j
            by_cases hj : g = j
            · subst j
              simpa [unitVec] using (show 1 ≤ z g from hpos)
            simp [unitVec, hj]
          simp only [hx, and_true]
          simp only [funext_iff, Pi.add_apply, Pi.sub_apply]
          exact forall_congr' fun j => (eq_tsub_iff_add_eq_of_le (hle j)).symm
        simp [hx]
      rw [he, measureReal_def]
      change (P ((fun ω => tallyAt (X ω) k) ⁻¹' {z - unitVec g} ∩
        (fun ω => X ω k) ⁻¹' {g})).toReal = _
      rw [(last_indep hm hi k).measure_inter_preimage_eq_mul
          {z - unitVec g} {g} (measurableSet_singleton _) (measurableSet_singleton _),
        ENNReal.toReal_mul, ← Measure.map_apply (show Measurable (fun ω => X ω k) from hm.eval)
          (measurableSet_singleton g), (hl k).map_eq]
      rfl
    · rename_i hz
      have hd : D g = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro ω ⟨hw, hx⟩
        change X ω k = g at hx
        change tallyAt (X ω) (k+1) = z at hw
        have h := congrFun hw g
        simp [tally_succ, hx, unitVec] at h
        omega
      rw [hd, measureReal_empty]
  · intro i j h
    exact Set.disjoint_left.mpr fun _ hi' hj' => h (hi'.2.symm.trans hj'.2)
  · exact fun g => (((tally_meas _).comp hm) (measurableSet_singleton z)).inter
      ((show Measurable (fun ω => X ω k) from hm.eval) (measurableSet_singleton g))

end TetrominoDeposition.Sh.Mirror
