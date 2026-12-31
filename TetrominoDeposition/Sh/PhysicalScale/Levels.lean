/-
Le Chen. II, Chapter 20. Adapted from Cell.PhysicalModulus modules TestSets GoodSet
BinsPerV for the length reward.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Penalty

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical Cell Endgame
open Cell.PhysicalModulus Cell.PhysicalScaleRatio

def sqCellGood (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (j m : ℕ)
    (b : Bool) (n : ℕ) : Set (Counts × Marks) :=
  sqPenGoodRec v0 (B (dyLen D j : ℝ)) (penAt C₀ A B D j b n)
    (z + (binK b n : ℝ) * cellW B D j)
    (relStart D j m) (relStart D j m + dyLen D j)

lemma sqMeasurableSet_cellGood (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (j m : ℕ) (b : Bool) (n : ℕ) :
    MeasurableSet (sqCellGood C₀ A v0 B z D j m b n) :=
  sqMeasurableSet_penGoodRec _ _ _ _ _ _

def sqBadRec (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) :
    Set (Counts × Marks) :=
  ⋃ (j : ℕ), ⋃ (_ : j ∈ Finset.range (J + 1)), ⋃ (m : ℕ),
    ⋃ (_ : m ∈ Finset.range (2 ^ j)), ⋃ (n : ℕ),
      (sqCellGood C₀ A v0 B z D j m true n)ᶜ ∪ (sqCellGood C₀ A v0 B z D j m false n)ᶜ

lemma sqMeasurableSet_badRec (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) : MeasurableSet (sqBadRec C₀ A v0 B z D J) := by
  apply Finset.measurableSet_biUnion
  intro j hj
  apply Finset.measurableSet_biUnion
  intro m hm
  apply MeasurableSet.iUnion
  intro n
  exact (sqMeasurableSet_cellGood C₀ A v0 B z D j m true n).compl.union
    (sqMeasurableSet_cellGood C₀ A v0 B z D j m false n).compl

def sqCellBadΩ {Ω : Type*} (f : Ω → Counts × Marks) (C₀ A : ℝ) (v0 : ℝ)
    (B : ℝ → ℝ) (z : ℝ) (D : Time) (j m : ℕ) : Set Ω :=
  ⋃ (n : ℕ), ({ω : Ω | f ω ∈ sqCellGood C₀ A v0 B z D j m true n}ᶜ ∪
    {ω : Ω | f ω ∈ sqCellGood C₀ A v0 B z D j m false n}ᶜ)

def sqLevelBadΩ {Ω : Type*} (f : Ω → Counts × Marks) (C₀ A : ℝ) (v0 : ℝ)
    (B : ℝ → ℝ) (z : ℝ) (D : Time) (j : ℕ) : Set Ω :=
  ⋃ (m : ℕ), ⋃ (_ : m ∈ Finset.range (2 ^ j)), sqCellBadΩ f C₀ A v0 B z D j m

def sqAllBadΩ {Ω : Type*} (f : Ω → Counts × Marks) (C₀ A : ℝ) (v0 : ℝ)
    (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) : Set Ω :=
  ⋃ (j : ℕ), ⋃ (_ : j ∈ Finset.range (J + 1)), sqLevelBadΩ f C₀ A v0 B z D j

lemma sqPreimage_badRec_eq_allBadΩ {Ω : Type*} (f : Ω → Counts × Marks)
    (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) :
    f ⁻¹' sqBadRec C₀ A v0 B z D J = sqAllBadΩ f C₀ A v0 B z D J := by
  ext ω
  simp [sqAllBadΩ, sqLevelBadΩ, sqCellBadΩ, sqBadRec]

def sqGoodLevelSet (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ)
    (k : ℕ) : Set (Counts × Marks) :=
  match k with
  | 0 => ∅
  | (n + 1) => (sqBadRec C₀ ((n + 1 : ℕ) : ℝ) v0 B z D J)ᶜ

lemma sqMeasurableSet_goodLevelSet (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) (k : ℕ) : MeasurableSet (sqGoodLevelSet C₀ v0 B z D J k) := by
  cases k with
  | zero => exact MeasurableSet.empty
  | succ n => exact (sqMeasurableSet_badRec C₀ ((n + 1 : ℕ) : ℝ) v0 B z D J).compl

def sqBadAllSet (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) :
    Set (Counts × Marks) :=
  ⋂ (n : ℕ), (sqGoodLevelSet C₀ v0 B z D J (n + 1))ᶜ

lemma sqMeasurableSet_badAllSet (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) : MeasurableSet (sqBadAllSet C₀ v0 B z D J) := by
  apply MeasurableSet.iInter
  intro n
  exact (sqMeasurableSet_goodLevelSet C₀ v0 B z D J (n + 1)).compl

def sqZPred (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ)
    (r : Counts × Marks) (k : ℕ) : Prop :=
  r ∈ sqGoodLevelSet C₀ v0 B z D J k ∨ r ∈ sqBadAllSet C₀ v0 B z D J

lemma sqZPred_meas (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ)
    (k : ℕ) : MeasurableSet {r : Counts × Marks | sqZPred C₀ v0 B z D J r k} := by
  have h1 := sqMeasurableSet_goodLevelSet C₀ v0 B z D J k
  have h2 := sqMeasurableSet_badAllSet C₀ v0 B z D J
  exact h1.union h2

lemma sqZPred_exists (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ)
    (r : Counts × Marks) : ∃ k : ℕ, sqZPred C₀ v0 B z D J r k := by
  by_cases hr : r ∈ sqBadAllSet C₀ v0 B z D J
  · exact ⟨0, Or.inr hr⟩
  · have hnex : ¬ ∀ n : ℕ, r ∈ (sqGoodLevelSet C₀ v0 B z D J (n + 1))ᶜ := by
      intro hforall
      apply hr
      exact Set.mem_iInter.mpr hforall
    obtain ⟨n, hn⟩ := not_forall.mp hnex
    have hmem : r ∈ sqGoodLevelSet C₀ v0 B z D J (n + 1) := by
      by_contra hno
      exact hn hno
    exact ⟨n + 1, Or.inl hmem⟩

def sqZIdx (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ)
    (r : Counts × Marks) : ℕ :=
  Nat.find (sqZPred_exists C₀ v0 B z D J r)

lemma sqZIdx_measurable (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) :
    Measurable (sqZIdx C₀ v0 B z D J) :=
  measurable_find (sqZPred_exists C₀ v0 B z D J) (sqZPred_meas C₀ v0 B z D J)

lemma sqZIdx_eq_zero_of_badAll (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) {r : Counts × Marks} (hr : r ∈ sqBadAllSet C₀ v0 B z D J) :
    sqZIdx C₀ v0 B z D J r = 0 := by
  have hle : sqZIdx C₀ v0 B z D J r ≤ 0 := Nat.find_le (Or.inr hr)
  omega

lemma sqZIdx_spec_not_badAll (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) {r : Counts × Marks} (hr : r ∉ sqBadAllSet C₀ v0 B z D J) :
    r ∈ sqGoodLevelSet C₀ v0 B z D J (sqZIdx C₀ v0 B z D J r) ∧
      sqZIdx C₀ v0 B z D J r ≠ 0 := by
  have hspec : sqZPred C₀ v0 B z D J r (sqZIdx C₀ v0 B z D J r) :=
    Nat.find_spec (sqZPred_exists C₀ v0 B z D J r)
  rcases hspec with hm | hb
  · refine ⟨hm, ?_⟩
    intro hzero
    rw [hzero] at hm
    simp [sqGoodLevelSet] at hm
  · exact absurd hb hr

lemma sqZIdx_not_mem_goodLevel_of_lt (C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) {r : Counts × Marks} {N : ℕ} (hN : N < sqZIdx C₀ v0 B z D J r) :
    r ∉ sqGoodLevelSet C₀ v0 B z D J N := by
  have hlt : N < Nat.find (sqZPred_exists C₀ v0 B z D J r) := hN
  have hmin : ¬ sqZPred C₀ v0 B z D J r N :=
    Nat.find_min (sqZPred_exists C₀ v0 B z D J r) hlt
  intro hmem
  exact hmin (Or.inl hmem)

def sqZRecVal (KZ C₀ : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ)
    (r : Counts × Marks) : ℝ :=
  KZ * ((sqZIdx C₀ v0 B z D J r : ℕ) : ℝ)

lemma sqZRecVal_nonneg {KZ : ℝ} (hKZ : 0 ≤ KZ) (C₀ v0 : ℝ) (B : ℝ → ℝ) (z : ℝ)
    (D : Time) (J : ℕ) (r : Counts × Marks) : 0 ≤ sqZRecVal KZ C₀ v0 B z D J r := by
  unfold sqZRecVal
  exact mul_nonneg hKZ (Nat.cast_nonneg _)

lemma sqZRecVal_measurable (KZ C₀ v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time) (J : ℕ) :
    Measurable (sqZRecVal KZ C₀ v0 B z D J) := by
  have hidx := sqZIdx_measurable C₀ v0 B z D J
  have hcast : Measurable (fun r : Counts × Marks =>
      ((sqZIdx C₀ v0 B z D J r : ℕ) : ℝ)) :=
    (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp hidx
  exact measurable_const.mul hcast

lemma sqZRecVal_eq_zero_of_badAll {KZ : ℝ} (C₀ v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    (J : ℕ) {r : Counts × Marks} (hr : r ∈ sqBadAllSet C₀ v0 B z D J) :
    sqZRecVal KZ C₀ v0 B z D J r = 0 := by
  unfold sqZRecVal
  simp [sqZIdx_eq_zero_of_badAll C₀ v0 B z D J hr]

lemma sqZRecVal_tail_subset {KZ C₀ : ℝ} (hKZ : 0 < KZ) (v0 : ℝ) (B : ℝ → ℝ)
    (z : ℝ) (D : Time) (J : ℕ) {h : ℝ} (hh : 1 ≤ h) :
    {r : Counts × Marks | h < sqZRecVal KZ C₀ v0 B z D J r} ⊆
      {r : Counts × Marks | r ∉ sqGoodLevelSet C₀ v0 B z D J ⌊h / KZ⌋₊} := by
  intro r hr
  change h < sqZRecVal KZ C₀ v0 B z D J r at hr
  change r ∉ sqGoodLevelSet C₀ v0 B z D J ⌊h / KZ⌋₊
  have hrba : r ∉ sqBadAllSet C₀ v0 B z D J := by
    intro hba
    have hz0 := sqZRecVal_eq_zero_of_badAll (KZ := KZ) C₀ v0 B z D J hba
    rw [hz0] at hr
    linarith
  have hdiv0 : 0 ≤ h / KZ := div_nonneg (by linarith) hKZ.le
  have hfloor_le : ((⌊h / KZ⌋₊ : ℕ) : ℝ) ≤ h / KZ := Nat.floor_le hdiv0
  have hr' : h < KZ * ((sqZIdx C₀ v0 B z D J r : ℕ) : ℝ) := hr
  have hdiv : h / KZ < ((sqZIdx C₀ v0 B z D J r : ℕ) : ℝ) :=
    (div_lt_iff₀ hKZ).mpr (by linarith)
  have hN_lt : ((⌊h / KZ⌋₊ : ℕ) : ℝ) < ((sqZIdx C₀ v0 B z D J r : ℕ) : ℝ) := by
    linarith
  have hNnat : ⌊h / KZ⌋₊ < sqZIdx C₀ v0 B z D J r := by exact_mod_cast hN_lt
  exact sqZIdx_not_mem_goodLevel_of_lt C₀ v0 B z D J hNnat

lemma sqCellGood_of_not_mem_badRec (C₀ A : ℝ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (D : Time)
    {J : ℕ} {r_slab : Counts × Marks} (hnot : r_slab ∉ sqBadRec C₀ A v0 B z D J)
    {j m : ℕ} (hj : j ≤ J) (hm : m < 2 ^ j) (bb : Bool) (nb : ℕ) :
    r_slab ∈ sqCellGood C₀ A v0 B z D j m bb nb := by
  by_contra hnc
  have hpair : r_slab ∈ (sqCellGood C₀ A v0 B z D j m true nb)ᶜ ∪
      (sqCellGood C₀ A v0 B z D j m false nb)ᶜ := by
    cases bb with
    | false => exact Or.inr hnc
    | true => exact Or.inl hnc
  have hj_mem : j ∈ Finset.range (J + 1) := by simp; omega
  have hm_mem : m ∈ Finset.range (2 ^ j) := by simp; omega
  have hmem : r_slab ∈ sqBadRec C₀ A v0 B z D J := by
    simp only [sqBadRec, Set.mem_iUnion]
    exact ⟨j, hj_mem, m, hm_mem, nb, hpair⟩
  exact hnot hmem

lemma sqPenWinPred_of_goodLevel {n : Counts} (hn : good n) (b : Marks) (w D : Time)
    (C₀ : ℝ) (k : ℕ) (v0 : ℝ) (B : ℝ → ℝ) (z : ℝ) (J j m : ℕ)
    (hgood : modSlab n b w (w + D) ∈ sqGoodLevelSet C₀ v0 B z D J (k + 1))
    (hj : j ≤ J) (hm : m < 2 ^ j) (hBs : 0 < B (dyLen D j : ℝ))
    (bb : Bool) (nb : ℕ) :
    sqPenWinPred n b v0 (B (dyLen D j : ℝ))
      (penAt C₀ ((k + 1 : ℕ) : ℝ) B D j bb nb)
      (w + relStart D j m) (w + (relStart D j m + dyLen D j))
      (z + (binK bb nb : ℝ) * cellW B D j) := by
  have hnot : modSlab n b w (w + D) ∉
      sqBadRec C₀ ((k + 1 : ℕ) : ℝ) v0 B z D J := hgood
  have hmem := sqCellGood_of_not_mem_badRec C₀ ((k + 1 : ℕ) : ℝ) v0 B z D
    hnot hj hm bb nb
  unfold sqCellGood at hmem
  exact (sqMem_penGoodRec_modSlab_iff hn b w D v0 (B (dyLen D j : ℝ))
    (penAt C₀ ((k + 1 : ℕ) : ℝ) B D j bb nb) (relStart D j m)
    (relStart D j m + dyLen D j) le_self_add (relStart_add_le hm) hBs _).mp hmem

def sqModZFun (KZ C₀ v0 t₀ : ℝ) (ht₀ : 0 < t₀) (B : ℝ → ℝ) :
    ℝ → Time → Time → (Counts × Marks) → ℝ :=
  fun z_param _w D r => sqZRecVal KZ C₀ v0 B z_param D (dyJ D t₀ ht₀) r

def sqBinsFactorG (w d : Time) (KZ C₀ v0 t₀ : ℝ) (ht₀ : 0 < t₀) (B : ℝ → ℝ)
    (θ z Wp Kpen : ℝ) (p : ℕ) (a b : ℤ) : Counts × Marks → ℝ≥0∞ :=
  binsFactor (sqModZFun KZ C₀ v0 t₀ ht₀ B) θ z Wp Kpen (gridT w d p) d a b

lemma sqModZFun_measurable (KZ C₀ v0 t₀ : ℝ) (ht₀ : 0 < t₀) (B : ℝ → ℝ)
    (z_param : ℝ) (wp d : Time) :
    Measurable (sqModZFun KZ C₀ v0 t₀ ht₀ B z_param wp d) :=
  sqZRecVal_measurable KZ C₀ v0 B z_param d (dyJ d t₀ ht₀)

lemma sqBinsFactorG_measurable {w d : Time} {KZ C₀ v0 t₀ : ℝ} {ht₀ : 0 < t₀}
    {B : ℝ → ℝ} {θ z Wp Kpen : ℝ} {p : ℕ} {a b : ℤ} :
    Measurable (sqBinsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z Wp Kpen p a b) :=
  binsFactor_measurable (sqModZFun_measurable KZ C₀ v0 t₀ ht₀ B (zLab z Wp a) (gridT w d p) d)

end TetrominoDeposition.Sh.PhysicalScale
