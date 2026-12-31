/-
Le Chen. Unit (iii) AffineTails: measurable finite-union event `enSet` of
`chainSet` events over the finite list family `S_lists`, with uniform probability
bound independent of `Kmax`, and its exponential bound in `z` when `q < 1` and
`k0` is bounded below linearly in `z`. The bound `B` is independent of the mesh
index, ready for `prob_le_of_ae_eventually`.
-/

module

public import TetrominoDeposition.Speed.AffineTails.ListFamily
public import TetrominoDeposition.Speed.AffineTails.ChainTrace

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped BigOperators
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

def listBase (c0 : ℕ) : ℝ := (3 : ℝ) / ((1 : ℝ) / 4) ^ c0

lemma listBase_pos (c0 : ℕ) : 0 < listBase c0 := by
  unfold listBase
  positivity

def enSet {S : Type*} (Cand : Time → Finset Time) (FStop : Time → ℤ → Time → Set S)
    (s : Time) (k0 Kmax : ℕ) (Vfun : ℕ → ℕ) (I_head : Finset ℤ) : Set S :=
  ⋃ m ∈ Finset.Icc k0 Kmax, ⋃ l ∈ S_lists m (Vfun m) I_head, chainSet Cand FStop s l

lemma mem_enSet_iff {S : Type*} {Cand : Time → Finset Time}
    {FStop : Time → ℤ → Time → Set S} {s : Time} {k0 Kmax : ℕ} {Vfun : ℕ → ℕ}
    {I_head : Finset ℤ} {ω : S} :
    ω ∈ enSet Cand FStop s k0 Kmax Vfun I_head ↔
      ∃ m ∈ Finset.Icc k0 Kmax, ∃ l ∈ S_lists m (Vfun m) I_head,
        ω ∈ chainSet Cand FStop s l := by
  unfold enSet
  simp only [Set.mem_iUnion, exists_prop]

lemma enSet_measurable {S : Type*} [MeasurableSpace S] (Cand : Time → Finset Time)
    (FStop : Time → ℤ → Time → Set S)
    (hFmeas : ∀ t i c, MeasurableSet (FStop t i c))
    (s : Time) (k0 Kmax : ℕ) (Vfun : ℕ → ℕ) (I_head : Finset ℤ) :
    MeasurableSet (enSet Cand FStop s k0 Kmax Vfun I_head) := by
  unfold enSet
  apply Finset.measurableSet_biUnion
  intro m _
  apply Finset.measurableSet_biUnion
  intro l _
  exact chainSet_measurable Cand FStop hFmeas l s

lemma enSet_prob_le {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] (Cand : Time → Finset Time)
    (FStop : Time → ℤ → Time → Set S) (s : Time) (k0 Kmax c0 : ℕ) (Vfun : ℕ → ℕ)
    (I_head : Finset ℤ) (p q : ℝ) (hp0 : 0 ≤ p) (hq1 : q < 1)
    (hq_def : q = listBase c0 * p)
    (hchain_p : ∀ l : List ℤ, P.real (chainSet Cand FStop s l) ≤ p ^ l.length)
    (hVfun : ∀ m ∈ Finset.Icc k0 Kmax, Vfun m ≤ c0 * m) :
    P.real (enSet Cand FStop s k0 Kmax Vfun I_head) ≤
      (((I_head.card : ℝ) * p) / (1 - q)) * q ^ k0 := by
  have hA0 : 0 < listBase c0 := listBase_pos c0
  have hq0 : 0 ≤ q := by rw [hq_def]; exact mul_nonneg hA0.le hp0
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hstep1 : P.real (enSet Cand FStop s k0 Kmax Vfun I_head) ≤
      ∑ m ∈ Finset.Icc k0 Kmax, ∑ l ∈ S_lists m (Vfun m) I_head,
        P.real (chainSet Cand FStop s l) := by
    unfold enSet
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    apply Finset.sum_le_sum
    intro m _
    exact measureReal_biUnion_finset_le _ _
  have hinner_eq : ∀ m ∈ Finset.Icc k0 Kmax,
      (∑ l ∈ S_lists m (Vfun m) I_head, P.real (chainSet Cand FStop s l)) ≤
        ((I_head.card : ℝ) * p) * q ^ m := by
    intro m hm
    have hsum1 : ∑ l ∈ S_lists m (Vfun m) I_head, P.real (chainSet Cand FStop s l) ≤
        ((S_lists m (Vfun m) I_head).card : ℝ) * p ^ (m + 1) := by
      calc ∑ l ∈ S_lists m (Vfun m) I_head, P.real (chainSet Cand FStop s l)
          ≤ ∑ _l ∈ S_lists m (Vfun m) I_head, p ^ (m + 1) := by
            apply Finset.sum_le_sum
            intro l hl
            have hlen := (S_lists_spec hl).1
            have h := hchain_p l
            rwa [hlen] at h
        _ = ((S_lists m (Vfun m) I_head).card : ℝ) * p ^ (m + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard' : ((S_lists m (Vfun m) I_head).card : ℝ) ≤
        (I_head.card : ℝ) * listBase c0 ^ m := S_lists_card_le (hVfun m hm)
    have hmulc := mul_le_mul_of_nonneg_right hcard' (pow_nonneg hp0 (m + 1))
    have hterm_eq : (I_head.card : ℝ) * listBase c0 ^ m * p ^ (m + 1) =
        ((I_head.card : ℝ) * p) * q ^ m := by
      rw [hq_def, mul_pow, pow_succ]
      ring
    exact le_trans hsum1 (by rw [← hterm_eq]; exact hmulc)
  calc P.real (enSet Cand FStop s k0 Kmax Vfun I_head)
      ≤ ∑ m ∈ Finset.Icc k0 Kmax, ∑ l ∈ S_lists m (Vfun m) I_head,
          P.real (chainSet Cand FStop s l) := hstep1
    _ ≤ ∑ m ∈ Finset.Icc k0 Kmax, ((I_head.card : ℝ) * p) * q ^ m :=
        Finset.sum_le_sum hinner_eq
    _ = ((I_head.card : ℝ) * p) * ∑ m ∈ Finset.Icc k0 Kmax, q ^ m := by
        rw [← Finset.mul_sum]
    _ ≤ ((I_head.card : ℝ) * p) * (q ^ k0 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (sum_pow_Icc_le hq0 hq1 k0 Kmax)
          (mul_nonneg (Nat.cast_nonneg _) hp0)
    _ = (((I_head.card : ℝ) * p) / (1 - q)) * q ^ k0 := by ring

def rateOfQ (α q : ℝ) : ℝ := -(α * Real.log q)

lemma rateOfQ_pos {α q : ℝ} (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < rateOfQ α q := by
  have hl := Real.log_neg hq0 hq1
  have h := mul_pos hα (neg_pos.mpr hl)
  unfold rateOfQ
  nlinarith

def constOfQ (Ih p q : ℝ) : ℝ := (Ih * p / (1 - q)) * Real.exp (-3 * Real.log q)

lemma constOfQ_pos {Ih p q : ℝ} (hIh : 0 < Ih) (hp : 0 < p) (_hq0 : 0 < q) (hq1 : q < 1) :
    0 < constOfQ Ih p q := by
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hp0 : 0 < Ih * p := mul_pos hIh hp
  unfold constOfQ
  positivity

lemma enSet_prob_le_exp {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] (Cand : Time → Finset Time)
    (FStop : Time → ℤ → Time → Set S) (s : Time) (k0 Kmax c0 : ℕ) (Vfun : ℕ → ℕ)
    (I_head : Finset ℤ) (p q : ℝ) (hp : 0 < p) (hq0 : 0 < q) (hq1 : q < 1)
    (hq_def : q = listBase c0 * p) (hIh : (0 : ℝ) < (I_head.card : ℝ))
    (α z : ℝ) (_hα : 0 < α) (hk0lo : α * z - 3 ≤ (k0 : ℝ))
    (hchain_p : ∀ l : List ℤ, P.real (chainSet Cand FStop s l) ≤ p ^ l.length)
    (hVfun : ∀ m ∈ Finset.Icc k0 Kmax, Vfun m ≤ c0 * m) :
    P.real (enSet Cand FStop s k0 Kmax Vfun I_head) ≤
      constOfQ (I_head.card : ℝ) p q * Real.exp (-(rateOfQ α q * z)) := by
  have hp0 : 0 ≤ p := le_of_lt hp
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hbase := enSet_prob_le P Cand FStop s k0 Kmax c0 Vfun I_head p q hp0 hq1 hq_def
    hchain_p hVfun
  have hlogq := Real.log_neg hq0 hq1
  have hk_mul : (k0 : ℝ) * Real.log q ≤ (α * z - 3) * Real.log q := by
    have h1 := mul_nonneg (sub_nonneg.mpr hk0lo) (neg_nonneg.mpr hlogq.le)
    nlinarith
  have hexp1 : q ^ k0 ≤ Real.exp ((α * z - 3) * Real.log q) := by
    rw [pow_eq_exp_log hq0 k0]
    exact Real.exp_le_exp.mpr hk_mul
  have hexp_eq : Real.exp ((α * z - 3) * Real.log q) =
      Real.exp (-(rateOfQ α q * z)) * Real.exp (-3 * Real.log q) := by
    rw [← Real.exp_add]
    congr 1
    unfold rateOfQ
    ring
  have hfac0 : (0 : ℝ) ≤ ((I_head.card : ℝ) * p) / (1 - q) := by positivity
  calc P.real (enSet Cand FStop s k0 Kmax Vfun I_head)
      ≤ (((I_head.card : ℝ) * p) / (1 - q)) * q ^ k0 := hbase
    _ ≤ (((I_head.card : ℝ) * p) / (1 - q)) * Real.exp ((α * z - 3) * Real.log q) :=
        mul_le_mul_of_nonneg_left hexp1 hfac0
    _ = constOfQ (I_head.card : ℝ) p q * Real.exp (-(rateOfQ α q * z)) := by
        rw [hexp_eq]
        unfold constOfQ
        ring

end AffineTails
end TetrominoDeposition.Speed
