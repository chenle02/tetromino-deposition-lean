/-
Le Chen. T:sh-order, I4b, following SQ1 Q5d part (a). Real-variable tools for the hits.
Adapted: Ages/GapHitsFirst.lean (first_level, here on Time) and Ages/GapPowerHits.lean
(gap_power_exponent, gap_power_hits, unchanged). Book, Chapters 14 and 20 S:power-records.
Adapted from Sh/Decay/HitsTools.lean for the upright bar (move reward 3/4).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import TetrominoDeposition.Graphical.Target
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.Sh.UprightSecants.Decay

open Graphical

/-- The first time in [1, T] at which a continuous function reaches a level above its value
at 1. Before that time the function stays at most the level. -/
lemma first_level {T : Time} {l : ℝ} {f : Time → ℝ} (hT : 1 ≤ T)
    (hf : ContinuousOn f (Icc 1 T)) (h₁ : f 1 ≤ l) (h₂ : l ≤ f T) :
    ∃ t ∈ Icc 1 T, f t = l ∧ ∀ r ∈ Icc 1 t, f r ≤ l := by
  have hc : IsCompact {r ∈ Icc 1 T | f r = l} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_eq hf continuousOn_const) (fun _ h => h.1)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hT hf (show l ∈ Icc (f 1) (f T) from ⟨h₁, h₂⟩)
  obtain ⟨t, ⟨ht, ht'⟩, hle⟩ := hc.exists_isLeast ⟨r, hr, he⟩
  refine ⟨t, ht, ht', ?_⟩
  intro s hs
  have hsT := hs.2.trans ht.2
  by_contra! h
  have hs' := hf.mono (Icc_subset_Icc_right hsT)
  obtain ⟨v, hv, hv'⟩ :=
    intermediate_value_Icc hs.1 hs' (show l ∈ Icc (f 1) (f s) from ⟨h₁, h.le⟩)
  have hts := (hle (show v ∈ {r ∈ Icc 1 T | f r = l} from
    ⟨⟨hv.1, hv.2.trans hsT⟩, hv'⟩)).trans hv.2
  exact h.ne (ht'.symm.trans (congrArg f (le_antisymm hts hs.2)))

variable {Y M K ξ : ℝ} {N : ℕ}

lemma gap_power_exponent (hY : 2 < Y) : ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ Y ^ ξ = 2 := by
  have hl := Real.log_pos (one_lt_two.trans hY)
  refine ⟨Real.log 2 / Real.log Y, div_pos (Real.log_pos one_lt_two) hl,
    (div_lt_one hl).mpr (Real.log_lt_log zero_lt_two hY), ?_⟩
  exact (Real.mul_log_eq_log_iff (zero_lt_two.trans hY) zero_lt_two).mp
    (div_mul_cancel₀ _ hl.ne')

/-- A time below the next power of Y is controlled by the hit at the
preceding complete block of N steps, or by the cap before any such block. -/
lemma gap_power_hits (hM : 1 < M) (hN : 1 ≤ N) (hK : 0 < K)
    (hY : 2 < Y) (hMY : M ^ N ≤ Y) (hξ : 0 < ξ) (hp : Y ^ ξ = 2)
    (f : ℝ → ℝ) (T : ℕ → ℝ) (ht : ∀ i, 1 ≤ T i ∧ T i ≤ M ^ (i + 1))
    (hc : ∀ t, 1 ≤ t → f t ≤ 1)
    (hr : ∀ s t, 1 ≤ s → s ≤ t → f t ≤ K * f s)
    (hh : ∀ i, f (T (i + N)) ≤ f (T i) / 2) :
    ∀ t : ℝ, 1 ≤ t → f t ≤ 4 * max 1 K * t ^ (-ξ) := by
  have hit (j : ℕ) : f (T (N * j)) ≤ 1 / 2 ^ j := by
    induction j with
    | zero => simpa only [mul_zero, pow_zero, div_one] using hc (T 0) (ht 0).1
    | succ j ih =>
      rw [Nat.mul_succ, pow_succ, div_mul_eq_div_div]
      exact (hh _).trans (div_le_div_of_nonneg_right ih zero_le_two)
  intro t ht₁
  have ht₀ := zero_lt_one.trans_le ht₁
  have hY₀ := zero_lt_two.trans hY
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ht₁ (one_lt_two.trans hY)
  have hpow : t ^ ξ ≤ 2 ^ (n + 1) := by
    refine (Real.rpow_le_rpow ht₀.le hn'.le hξ.le).trans_eq ?_
    rw [← Real.rpow_pow_comm hY₀.le, hp]
  rw [Real.rpow_neg ht₀.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht₀ _)]
  cases n with
  | zero =>
    refine (mul_le_mul (hc t ht₁) hpow (Real.rpow_nonneg ht₀.le _) zero_le_one).trans ?_
    norm_num
    linarith only [le_max_left (1:ℝ) K]
  | succ j =>
    have htj : T (N * j) ≤ t := by
      refine (ht _).2.trans (le_trans ?_ hn)
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hMY (j + 1))
      rw [← pow_mul, Nat.mul_succ]
      exact pow_le_pow_right₀ hM.le (Nat.add_le_add_left hN _)
    have hf : f t ≤ K / 2 ^ j := by
      refine (hr _ _ (ht _).1 htj).trans
        ((mul_le_mul_of_nonneg_left (hit j) hK.le).trans_eq ?_)
      rw [← mul_div_assoc, mul_one]
    refine (mul_le_mul hf hpow (Real.rpow_nonneg ht₀.le _) (by positivity)).trans ?_
    calc
      _ = 4 * K := by
        rw [pow_succ, pow_succ]
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

end TetrominoDeposition.Sh.UprightSecants.Decay
