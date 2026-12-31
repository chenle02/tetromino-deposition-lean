/-
A probability bound for ordered hits on uniform grids. The two sets of
spatial offsets are arbitrary. Hits already required in later bins form
the induction parameter F and are charged only once.
-/
module

public import TetrominoDeposition.Graphical.Mesh
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Filter Set
open scoped NNReal

namespace TetrominoDeposition.Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

/-- k hits among the first m bins, in strictly decreasing bin order. -/
def ordered (N : Ω → Counts) (s r : Time) (J C : Finset ℤ) :
    ℕ → ℤ → ℕ → Set Ω
  | 0, _, _ => univ
  | k+1, x, m =>
    ⋃ i ∈ Finset.range m, ⋃ j ∈ J, ⋃ c ∈ C,
      occupied N s r (x-j,i) ∩ ordered N s r J C k (x-j+c) i

lemma measurable_ordered (h : Clocks P N) (s r : Time) (J C : Finset ℤ)
    (k : ℕ) (x : ℤ) (m : ℕ) : MeasurableSet (ordered N s r J C k x m) := by
  induction k generalizing x m with
  | zero => simp [ordered]
  | succ k ih =>
    rw [ordered]
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ =>
          (measurable_occupied h _ _ _).inter (ih _ _)

lemma sum_choose (m k : ℕ) : (∑ i ∈ Finset.range m, (i.choose k : ℝ)) = m.choose (k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, add_comm]

lemma bound_union {ι : Type*} (I : Finset ι) (A : Set Ω) (E : ι → Set Ω)
    (b : ι → ℝ) (hb : ∀ i ∈ I, P.real (A ∩ E i) ≤ b i) :
    P.real (A ∩ ⋃ i ∈ I, E i) ≤ ∑ i ∈ I, b i := by
  simp_rw [Set.inter_iUnion]
  exact (measureReal_biUnion_finset_le I _).trans (Finset.sum_le_sum hb)

lemma bound_union_const {ι : Type*} (I : Finset ι) (A : Set Ω) (E : ι → Set Ω)
    (b : ℝ) (hb : ∀ i ∈ I, P.real (A ∩ E i) ≤ b) :
    P.real (A ∩ ⋃ i ∈ I, E i) ≤ I.card * b := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using bound_union I A E (fun _ => b) hb

lemma ordered_joint (h : Clocks P N) (s r : Time) (J C : Finset ℤ)
    (k : ℕ) (x : ℤ) (m : ℕ) (F : Finset (ℤ × ℕ)) (hf : ∀ p ∈ F, m ≤ p.2) :
    P.real (allHit N s r F ∩ ordered N s r J C k x m) ≤
      P.real (allHit N s r F) * m.choose k * (J.card * C.card * (r : ℝ))^k := by
  induction k generalizing x m F with
  | zero => simp [ordered]
  | succ k ih =>
    let L : ℝ := J.card * C.card * (r : ℝ)
    let B (i : ℕ) := P.real (allHit N s r F) * r * (i.choose k : ℝ) * L^k
    rw [ordered]
    refine le_trans (bound_union (Finset.range m) _ _ (fun i => J.card * (C.card * B i)) ?_) ?_
    · intro i hi
      have him := Finset.mem_range.mp hi
      refine bound_union_const J _ _ _ fun j _ => ?_
      refine bound_union_const C _ _ _ fun c _ => ?_
      let p := (x-j,i)
      have hp : p ∉ F := fun hm => him.not_ge (hf p hm)
      have hb : ∀ q ∈ insert p F, i ≤ q.2 := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact le_rfl
        · exact him.le.trans (hf _ hq)
      have he : allHit N s r F ∩ occupied N s r p = allHit N s r (insert p F) := by
        rw [inter_comm, allHit, allHit, Finset.set_biInter_insert]
      rw [← Set.inter_assoc, he]
      exact (ih (x-j+c) i (insert p F) hb).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hit_insert h s r hp) (Nat.cast_nonneg _))
          (by positivity))
    · unfold B L
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
        sum_choose, pow_succ]
      exact le_of_eq (by ring)

variable [IsProbabilityMeasure P]

theorem ordered_bound (h : Clocks P N) (s r : Time) (J C : Finset ℤ)
    (k : ℕ) (x : ℤ) (m : ℕ) :
    P.real (ordered N s r J C k x m) ≤
      (J.card * C.card * (m * (r : ℝ)))^k / k.factorial := by
  have hb := ordered_joint h s r J C k x m ∅ (by simp)
  simp only [allHit, Finset.notMem_empty, iInter_of_empty, iInter_const, univ_inter,
    probReal_univ, one_mul] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k m)
    (by positivity)).trans ?_)
  apply le_of_eq
  rw [div_mul_eq_mul_div, ← mul_pow]
  congr 2
  ring

end TetrominoDeposition.Graphical
