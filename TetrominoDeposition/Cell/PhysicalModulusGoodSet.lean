/-
Le Chen. B09 good slab record level sets, badAll fallback, Nat.find first-success index,
measurable nonnegative integer-valued Z on records, pointwise tail subset, and good-level
penWinPred extraction.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusTestSets
public import TetrominoDeposition.Cell.PhysicalModulusBridge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

def goodLevelSet (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ)
    (k : ℕ) : Set (Counts × Marks) :=
  match k with
  | 0 => ∅
  | (n + 1) => (badRec C₀ ((n + 1 : ℕ) : ℝ) v0 B z D J)ᶜ

lemma measurableSet_goodLevelSet (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) (k : ℕ) : MeasurableSet (goodLevelSet C₀ v0 B z D J k) := by
  cases k with
  | zero => exact MeasurableSet.empty
  | succ n => exact (measurableSet_badRec C₀ ((n + 1 : ℕ) : ℝ) v0 B z D J).compl

def badAllSet (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) :
    Set (Counts × Marks) :=
  ⋂ (n : ℕ), (goodLevelSet C₀ v0 B z D J (n + 1))ᶜ

lemma measurableSet_badAllSet (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) : MeasurableSet (badAllSet C₀ v0 B z D J) := by
  apply MeasurableSet.iInter
  intro n
  exact (measurableSet_goodLevelSet C₀ v0 B z D J (n + 1)).compl

def zPred (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ)
    (r : Counts × Marks) (k : ℕ) : Prop :=
  r ∈ goodLevelSet C₀ v0 B z D J k ∨ r ∈ badAllSet C₀ v0 B z D J

lemma zPred_meas (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ)
    (k : ℕ) : MeasurableSet {r : Counts × Marks | zPred C₀ v0 B z D J r k} := by
  have h1 := measurableSet_goodLevelSet C₀ v0 B z D J k
  have h2 := measurableSet_badAllSet C₀ v0 B z D J
  exact h1.union h2

lemma zPred_exists (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ)
    (r : Counts × Marks) : ∃ k : ℕ, zPred C₀ v0 B z D J r k := by
  by_cases hr : r ∈ badAllSet C₀ v0 B z D J
  · exact ⟨0, Or.inr hr⟩
  · have hnex : ¬ ∀ n : ℕ, r ∈ (goodLevelSet C₀ v0 B z D J (n + 1))ᶜ := by
      intro hforall
      apply hr
      exact Set.mem_iInter.mpr hforall
    obtain ⟨n, hn⟩ := not_forall.mp hnex
    have hmem : r ∈ goodLevelSet C₀ v0 B z D J (n + 1) := by
      by_contra hno
      exact hn hno
    exact ⟨n + 1, Or.inl hmem⟩

def zIdx (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ)
    (r : Counts × Marks) : ℕ :=
  Nat.find (zPred_exists C₀ v0 B z D J r)

lemma zIdx_measurable (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) :
    Measurable (zIdx C₀ v0 B z D J) :=
  measurable_find (zPred_exists C₀ v0 B z D J) (zPred_meas C₀ v0 B z D J)

lemma zIdx_eq_zero_of_badAll (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) {r : Counts × Marks} (hr : r ∈ badAllSet C₀ v0 B z D J) :
    zIdx C₀ v0 B z D J r = 0 := by
  have hle : zIdx C₀ v0 B z D J r ≤ 0 := Nat.find_le (Or.inr hr)
  omega

lemma zIdx_spec_not_badAll (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) {r : Counts × Marks} (hr : r ∉ badAllSet C₀ v0 B z D J) :
    r ∈ goodLevelSet C₀ v0 B z D J (zIdx C₀ v0 B z D J r) ∧
      zIdx C₀ v0 B z D J r ≠ 0 := by
  have hspec : zPred C₀ v0 B z D J r (zIdx C₀ v0 B z D J r) :=
    Nat.find_spec (zPred_exists C₀ v0 B z D J r)
  rcases hspec with hm | hb
  · refine ⟨hm, ?_⟩
    intro hzero
    rw [hzero] at hm
    simp [goodLevelSet] at hm
  · exact absurd hb hr

lemma zIdx_not_mem_goodLevel_of_lt (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) {r : Counts × Marks} {N : ℕ} (hN : N < zIdx C₀ v0 B z D J r) :
    r ∉ goodLevelSet C₀ v0 B z D J N := by
  have hlt : N < Nat.find (zPred_exists C₀ v0 B z D J r) := hN
  have hmin : ¬ zPred C₀ v0 B z D J r N :=
    Nat.find_min (zPred_exists C₀ v0 B z D J r) hlt
  intro hmem
  exact hmin (Or.inl hmem)

/-- Record-valued Z candidate (KZ times first-success index). -/
def zRecVal (KZ C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ)
    (r : Counts × Marks) : ℝ :=
  KZ * ((zIdx C₀ v0 B z D J r : ℕ) : ℝ)

lemma zRecVal_nonneg {KZ : ℝ} (hKZ : 0 ≤ KZ) (C₀ v0 : ℝ) (B : ℝ → ℝ) (z : ℝ)
    (D : Time) (J : ℕ) (r : Counts × Marks) : 0 ≤ zRecVal KZ C₀ v0 B z D J r := by
  unfold zRecVal
  exact mul_nonneg hKZ (Nat.cast_nonneg _)

lemma zRecVal_measurable (KZ C₀ v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) :
    Measurable (zRecVal KZ C₀ v0 B z D J) := by
  have hidx := zIdx_measurable C₀ v0 B z D J
  have hcast : Measurable (fun r : Counts × Marks =>
      ((zIdx C₀ v0 B z D J r : ℕ) : ℝ)) :=
    (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp hidx
  exact measurable_const.mul hcast

lemma zRecVal_eq_zero_of_badAll {KZ : ℝ} (C₀ v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) {r : Counts × Marks} (hr : r ∈ badAllSet C₀ v0 B z D J) :
    zRecVal KZ C₀ v0 B z D J r = 0 := by
  unfold zRecVal
  simp [zIdx_eq_zero_of_badAll C₀ v0 B z D J hr]

/-- Pointwise subset of the tail event into failure of good level floor(h/KZ). -/
lemma zRecVal_tail_subset {KZ C₀ : ℝ} (hKZ : 0 < KZ) (v0 : ℝ) (B : ℝ → ℝ)
    (z : ℝ) (D : Time) (J : ℕ) {h : ℝ} (hh : 1 ≤ h) :
    {r : Counts × Marks | h < zRecVal KZ C₀ v0 B z D J r} ⊆
      {r : Counts × Marks | r ∉ goodLevelSet C₀ v0 B z D J ⌊h / KZ⌋₊} := by
  intro r hr
  change h < zRecVal KZ C₀ v0 B z D J r at hr
  change r ∉ goodLevelSet C₀ v0 B z D J ⌊h / KZ⌋₊
  have hrba : r ∉ badAllSet C₀ v0 B z D J := by
    intro hba
    have hz0 := zRecVal_eq_zero_of_badAll (KZ := KZ) C₀ v0 B z D J hba
    rw [hz0] at hr
    linarith
  have hdiv0 : 0 ≤ h / KZ := div_nonneg (by linarith) hKZ.le
  have hfloor_le : ((⌊h / KZ⌋₊ : ℕ) : ℝ) ≤ h / KZ := Nat.floor_le hdiv0
  have hr' : h < KZ * ((zIdx C₀ v0 B z D J r : ℕ) : ℝ) := hr
  have hdiv : h / KZ < ((zIdx C₀ v0 B z D J r : ℕ) : ℝ) :=
    (div_lt_iff₀ hKZ).mpr (by linarith)
  have hN_lt : ((⌊h / KZ⌋₊ : ℕ) : ℝ) < ((zIdx C₀ v0 B z D J r : ℕ) : ℝ) := by
    linarith
  have hNnat : ⌊h / KZ⌋₊ < zIdx C₀ v0 B z D J r := by exact_mod_cast hN_lt
  exact zIdx_not_mem_goodLevel_of_lt C₀ v0 B z D J hNnat

lemma cellGood_of_not_mem_badRec (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    {J : ℕ} {r_slab : Counts × Marks} (hnot : r_slab ∉ badRec C₀ A v0 B z D J)
    {j m : ℕ} (hj : j ≤ J) (hm : m < 2 ^ j) (bb : Bool) (nb : ℕ) :
    r_slab ∈ cellGood C₀ A v0 B z D j m bb nb := by
  by_contra hnc
  have hpair : r_slab ∈ (cellGood C₀ A v0 B z D j m true nb)ᶜ ∪
      (cellGood C₀ A v0 B z D j m false nb)ᶜ := by
    cases bb with
    | false => exact Or.inr hnc
    | true => exact Or.inl hnc
  have hj_mem : j ∈ Finset.range (J + 1) := by simp; omega
  have hm_mem : m ∈ Finset.range (2 ^ j) := by simp; omega
  have hmem : r_slab ∈ badRec C₀ A v0 B z D J := by
    simp only [badRec, Set.mem_iUnion]
    exact ⟨j, hj_mem, m, hm_mem, nb, hpair⟩
  exact hnot hmem

lemma penWinPred_of_goodLevel {n : Counts} (hn : good n) (b : Marks) (w D : Time)
    (C₀ : ℝ) (k : ℕ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (J j m : ℕ)
    (hgood : modSlab n b w (w + D) ∈ goodLevelSet C₀ v0 B z D J (k + 1))
    (hj : j ≤ J) (hm : m < 2 ^ j) (hBs : 0 < B (dyLen D j : ℝ))
    (bb : Bool) (nb : ℕ) :
    penWinPred n b v0 (B (dyLen D j : ℝ))
      (penAt C₀ ((k + 1 : ℕ) : ℝ) B D j bb nb)
      (w + relStart D j m) (w + (relStart D j m + dyLen D j))
      (z + (binK bb nb : ℝ) * cellW B D j) := by
  have hnot : modSlab n b w (w + D) ∉
      badRec C₀ ((k + 1 : ℕ) : ℝ) v0 B z D J := hgood
  have hmem := cellGood_of_not_mem_badRec C₀ ((k + 1 : ℕ) : ℝ) v0 B z D
    hnot hj hm bb nb
  unfold cellGood at hmem
  exact (mem_penGoodRec_modSlab_iff hn b w D v0 (B (dyLen D j : ℝ))
    (penAt C₀ ((k + 1 : ℕ) : ℝ) B D j bb nb) (relStart D j m)
    (relStart D j m + dyLen D j) le_self_add (relStart_add_le hm) hBs _).mp hmem

end PhysicalModulus

end TetrominoDeposition.Cell
