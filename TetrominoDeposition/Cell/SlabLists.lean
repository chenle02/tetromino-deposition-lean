/-
Le Chen. Lists of one starting site and one level for each slab. Tests of disjoint slabs are
independent, so a list with a large total level is unlikely, and so is the existence of any
such list. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LocalTests
public import TetrominoDeposition.Cell.DisjointRegions

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell.Slab

open Graphical SpatialTest

/-- Some list of sites in Λ, one for each slab, passes tests of total level M. -/
def chosen {k : ℕ} (E : Fin k → ℤ → ℕ → Set ClockField) (Λ : Finset ℤ) (M : ℕ) :
    Set ClockField :=
  ⋃ x ∈ Fintype.piFinset (fun _ : Fin k => Λ),
    ⋃ a ∈ (Fintype.piFinset (fun _ : Fin k => Finset.range (M+1))).filter
      (fun a => ∑ j, a j = M), ⋂ j, E j (x j) (a j)

lemma local_iInter {A : Tag → Set Time} {ι : Type*} [Countable ι] {G : ι → Set ClockField}
    (h : ∀ i, IsLocal A (G i)) : IsLocal A (⋂ i, G i) := by
  choose D hD e using h
  exact ⟨⋂ i, D i,MeasurableSet.iInter hD,by rw [preimage_iInter]; exact iInter_congr e⟩

lemma local_biUnion {A : Tag → Set Time} {ι : Type*} [Countable ι] (S : Finset ι)
    {G : ι → Set ClockField} (h : ∀ i ∈ S, IsLocal A (G i)) : IsLocal A (⋃ i ∈ S, G i) := by
  refine IsLocal.iUnion fun i => ?_
  by_cases hi : i ∈ S
  · rw [show (⋃ (_ : i ∈ S), G i) = G i by simp [hi]]; exact h i hi
  · rw [show (⋃ (_ : i ∈ S), G i) = ∅ by simp [hi]]; exact isLocal_empty A

lemma chosen_local {k : ℕ} {E : Fin k → ℤ → ℕ → Set ClockField} {A : Tag → Set Time}
    {Λ : Finset ℤ} {M : ℕ} (h : ∀ j, ∀ x ∈ Λ, ∀ a ≤ M, IsLocal A (E j x a)) :
    IsLocal A (chosen E Λ M) :=
  local_biUnion _ fun x hx => local_biUnion _ fun a ha => local_iInter fun j =>
    h j (x j) (Fintype.mem_piFinset.1 hx j) (a j) (Nat.lt_succ_iff.1
      (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 ha).1 j)))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

theorem chosen_prob (h : MarkedClocks α P N B) {k : ℕ} {E : Fin k → ℤ → ℕ → Set ClockField}
    {A : Fin k → Tag → Set Time} (hd : ∀ p, Pairwise fun i j => Disjoint (A i p) (A j p))
    {Λ : Finset ℤ} {M : ℕ} (hE : ∀ j, ∀ x ∈ Λ, ∀ a ≤ M, IsLocal (A j) (E j x a)) {p : ℝ}
    (hp : 0 ≤ p) (hP : ∀ j, ∀ x ∈ Λ, ∀ a ≤ M,
      P {ω | fieldOf (N ω) (B ω) ∈ E j x a} ≤ ENNReal.ofReal (p^a)) :
    P {ω | fieldOf (N ω) (B ω) ∈ chosen E Λ M} ≤
      ENNReal.ofReal (((Λ.card : ℝ) * (M+1))^k * p^M) := by
  classical
  have one : ∀ (x : Fin k → ℤ) (a : Fin k → ℕ), (∀ j, x j ∈ Λ) →
      (∀ j, a j ≤ M) → ∑ j, a j = M →
      P {ω | ∀ j, fieldOf (N ω) (B ω) ∈ E j (x j) (a j)} ≤ ENNReal.ofReal (p^M) := by
    intro x a hx hM ha
    choose D hD e using fun j => hE j (x j) (hx j) (a j) (hM j)
    have g := (regions_independent h hd).measure_inter_preimage_eq_mul Finset.univ
      (sets := D) fun j _ => hD j
    have e₁ : {ω | ∀ j, fieldOf (N ω) (B ω) ∈ E j (x j) (a j)} =
        ⋂ j ∈ (Finset.univ : Finset (Fin k)), (region (A j) ∘ clocksOf N B) ⁻¹' D j := by
      ext ω
      simp only [mem_ofPred_eq, Finset.mem_univ, iInter_true, mem_iInter]
      refine forall_congr' fun j => ?_
      rw [e j]; rfl
    rw [e₁, g]
    calc ∏ j, P ((region (A j) ∘ clocksOf N B) ⁻¹' D j)
        ≤ ∏ j, ENNReal.ofReal (p^(a j)) := Finset.prod_le_prod' fun j _ => by
          have := hP j (x j) (hx j) (a j) (hM j)
          rw [e j] at this; exact this
      _ = ENNReal.ofReal (p^M) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => pow_nonneg hp _,
            Finset.prod_pow_eq_pow_sum, ha]
  let X := Fintype.piFinset (fun _ : Fin k => Λ)
  let Y := (Fintype.piFinset (fun _ : Fin k => Finset.range (M+1))).filter
    (fun a => ∑ j, a j = M)
  have e₂ : {ω | fieldOf (N ω) (B ω) ∈ chosen E Λ M} ⊆
      ⋃ x ∈ X, ⋃ a ∈ Y, {ω | ∀ j, fieldOf (N ω) (B ω) ∈ E j (x j) (a j)} := by
    intro ω hω
    obtain ⟨x,hx,hω⟩ := mem_iUnion₂.1 hω
    obtain ⟨a,ha,hω⟩ := mem_iUnion₂.1 hω
    exact mem_iUnion₂.2 ⟨x,hx,mem_iUnion₂.2 ⟨a,ha,mem_iInter.1 hω⟩⟩
  have hX : X.card = Λ.card^k := by simp [X]
  have hY : Y.card ≤ (M+1)^k := (Finset.card_filter_le _ _).trans (by simp)
  have inner : ∀ x ∈ X, P (⋃ a ∈ Y, {ω | ∀ j, fieldOf (N ω) (B ω) ∈ E j (x j) (a j)}) ≤
      ((M+1)^k : ℕ) * ENNReal.ofReal (p^M) := fun x hx => by
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun a ha => one x a (Fintype.mem_piFinset.1 hx)
        (fun j => Nat.lt_succ_iff.1 (Finset.mem_range.1
          (Fintype.mem_piFinset.1 (Finset.mem_filter.1 ha).1 j))) (Finset.mem_filter.1 ha).2).trans ?_)
    rw [nsmul_eq_mul]; gcongr
  refine (measure_mono e₂).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ inner).trans (le_of_eq ?_)))
  rw [nsmul_eq_mul, hX, ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  congr 1
  rw [← Nat.cast_mul, ← ENNReal.ofReal_natCast]
  congr 1
  push_cast; rw [mul_pow]

lemma lower_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι → ℕ) :
    ∀ M ≤ ∑ j ∈ S, a j, ∃ c : ι → ℕ, (∀ j, c j ≤ a j) ∧ ∑ j ∈ S, c j = M := by
  intro M
  induction M with
  | zero => exact fun _ => ⟨0,fun _ => Nat.zero_le _,by simp⟩
  | succ M ih =>
    intro hM
    obtain ⟨c,hc,hs⟩ := ih (by omega)
    obtain ⟨i,hi,hlt⟩ := Finset.exists_lt_of_sum_lt (s := S) (f := c) (g := a) (by omega)
    refine ⟨fun j => c j + if j = i then 1 else 0,fun j => ?_,?_⟩
    · by_cases e : j = i
      · subst e; simp only [ite_true]; omega
      · simp only [e, ite_false]; exact hc j
    · rw [Finset.sum_add_distrib, hs, Finset.sum_ite_eq' S i, ite_eq_left hi]

/-- Outside the test, any list of sites in Λ has levels a j of total below M,
and fails the next test in each slab. -/
theorem levels_of {k M : ℕ} (hM : 1 ≤ M) {E : ℕ → ℤ → ℕ → Set ClockField}
    (h0 : ∀ j x, E j x 0 = univ) {Λ : Finset ℤ} {x : ℕ → ℤ} (hx : ∀ j < k, x j ∈ Λ)
    {y : ClockField} (hy : y ∉ chosen (k := k) (fun j => E j) Λ M) :
    ∃ a : ℕ → ℕ, ∑ j ∈ Finset.range k, a j < M ∧ ∀ j < k, y ∉ E j (x j) (a j + 1) := by
  classical
  let Q : ℕ → ℕ → Prop := fun j c => ∀ b ≤ c, y ∈ E j (x j) b
  let a : ℕ → ℕ := fun j => Nat.findGreatest (Q j) M
  have hQ : ∀ j, Q j (a j) := fun j =>
    Nat.findGreatest_spec (P := Q j) (Nat.zero_le M) fun b hb => by
      rw [Nat.le_zero.1 hb, h0]; trivial
  have hs : ∑ j ∈ Finset.range k, a j < M := by
    by_contra hge
    obtain ⟨c,hc,hcs⟩ := lower_sum (Finset.range k) a M (not_lt.1 hge)
    rw [← Fin.sum_univ_eq_sum_range] at hcs
    refine hy (mem_iUnion₂.2 ⟨fun j => x j,?_,mem_iUnion₂.2 ⟨fun j => c j,?_,mem_iInter.2 fun j =>
      hQ j (c j) (hc j)⟩⟩)
    · exact Fintype.mem_piFinset.2 fun j => hx j j.2
    · refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 ?_,hcs⟩
      exact Nat.lt_succ_of_le ((hc j).trans (Nat.findGreatest_le M))
  refine ⟨a,hs,fun j hj hE => ?_⟩
  have ha : a j < M := lt_of_le_of_lt
    (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)) hs
  have : a j + 1 ≤ a j := Nat.le_findGreatest (P := Q j) ha fun b hb => by
    rcases Nat.le_succ_iff.1 hb with g | g
    · exact hQ j b g
    · rw [g]; exact hE
  omega

end TetrominoDeposition.Cell.Slab
