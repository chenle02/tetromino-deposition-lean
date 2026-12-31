/-
Le Chen. Proof: from one age on, common to all fractions, all tests of an
interval hold together except with probability C exp(-2n). Every constant comes before the
space.
-/
module

public import TetrominoDeposition.Mix.PathTotal
public import TetrominoDeposition.Mix.PathShort
public import TetrominoDeposition.Mix.ScaleTarget
public import TetrominoDeposition.Mix.ShortfallTarget
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.PathMotion

open Ages Graphical Cell
open Ages (Diagram)

/-- The number of sites of a bin. -/
lemma bin_card {z w : ℝ} (hw : 0 ≤ w) (k : ℤ) :
    ((Finset.Icc (binLo z w k) (binHi z w k)).card : ℝ) ≤ w + 1 := by
  have h₁ := Int.le_ceil (z + k * w)
  have h₂ := Int.floor_le (z + (k + 1) * w)
  rw [Int.card_Icc]
  rcases le_total 0 (binHi z w k + 1 - binLo z w k) with h | h
  · have : ((binHi z w k + 1 - binLo z w k).toNat : ℝ) =
        ((binHi z w k + 1 - binLo z w k : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [this]
    push_cast
    unfold binHi binLo
    linarith
  · rw [Int.toNat_of_nonpos h]
    push_cast
    linarith

lemma height_ge {n : ℝ} (hn : 0 ≤ n) (j : ℕ) (k : ℤ) : 1/2 ≤ height n j k := by
  have h₁ : Real.log 2 ≤ Real.log (2 + |(k:ℝ)|) :=
    Real.log_le_log two_pos (le_add_of_nonneg_right (abs_nonneg _))
  have h₂ := Real.log_two_gt_d9
  have := Nat.cast_nonneg (α := ℝ) j
  unfold height
  linarith

section Grid

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The factor of the redraw bound in a cell of length at most U. -/
def cellBound (U n : ℝ) (J : ℕ) (k : ℤ) : ℝ := (2 + U) * height n J k

/-- The cell m of length u after the age e, as a sticky time. -/
def cellAge (e u : ℝ) (m : ℕ) : Time := (e + m * u).toNNReal

lemma cellAge_coe {e u : ℝ} (he : 0 ≤ e) (hu : 0 ≤ u) (m : ℕ) :
    ((cellAge e u m : Time) : ℝ) = e + m * u := Real.coe_toNNReal _ (by positivity)

/-- Some cell of the last level has a wild path. -/
lemma cells_wild {U u B n e : ℝ} (hu : 0 ≤ u) (huU : u ≤ U) (hB : B ^ 2 ≤ U) (hn : 0 ≤ n)
    (he : 0 ≤ e) (z : ℝ) (J : ℕ) :
    X.law.real {ω | ∃ m < 2 ^ J, ∃ k, ω ∈ wild X (cellBound U n J k) (cellAge e u m)
      (cellAge e u (m+1)) (Finset.Icc (binLo z (B^2) k) (binHi z (B^2) k))} ≤
        2 * binSum * (3 * (U + 1)) * Real.exp (-(2*n)) := by
  have := X.prob
  have hU : 0 ≤ U := hu.trans huU
  have h := grid_union (P := X.law) (C := 3 * (U + 1)) (n := n) (by positivity) J
    (fun j m k => if j = J then wild X (cellBound U n J k) (cellAge e u m) (cellAge e u (m+1))
      (Finset.Icc (binLo z (B^2) k) (binHi z (B^2) k)) else ∅) fun j _ m _ k => by
    by_cases hj : j = J
    · subst hj
      simp only [ite_true]
      have hh := height_ge hn j k
      have hR : 1 ≤ cellBound U n j k := by unfold cellBound; nlinarith
      have hc₀ := cellAge_coe he hu m
      have hc₁ := cellAge_coe he hu (m+1)
      push_cast at hc₁
      refine (wild_prob X hR (NNReal.coe_le_coe.1 (by rw [hc₀, hc₁]; nlinarith)) ?_ _).trans ?_
      · rw [hc₀, hc₁]
        unfold cellBound
        nlinarith
      · have h₁ := (bin_card (z := z) (sq_nonneg B) k).trans (add_le_add_left hB 1)
        have h₂ : Real.exp (-3 * cellBound U n j k) ≤ Real.exp (-(2 * height n j k)) :=
          Real.exp_le_exp.2 (by unfold cellBound; nlinarith)
        gcongr
    · simp only [hj, ite_false, measureReal_empty]
      positivity
  refine (measureReal_mono fun ω => ?_).trans h
  rintro ⟨m, hm, k, hk⟩
  exact ⟨J, le_rfl, m, hm, k, by simpa only [ite_true] using hk⟩

end Grid

/-- **All tests together.** The exponent a, the constants and the first age are common to all
fractions. For an interval of length t there are a last level J, whose cells have a length of at
most U, and the scales A j of the levels. Off an event of probability C exp(-2n), and for almost
every point, all tests at the height n hold. -/
theorem all_tests.{v} (hS : UniformScale.{v}) (hD : UniformDisplacement.{v})
    (hR : UniformScaleRatio.{v}) :
    ∃ a U H W C : ℝ, 0 < a ∧ a ≤ 1/4 ∧ 1 ≤ U ∧ 0 ≤ H ∧ 0 ≤ W ∧ 0 < C ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), U ≤ t → IsScale X t A →
        ∃ (J : ℕ) (B : ℕ → ℝ), B 0 = A ∧ t / 2 ^ J ≤ U ∧
          ∀ e z n : ℝ, 0 ≤ e → 0 ≤ n → ∃ E : Set S,
            X.law.real E ≤ C * Real.exp (-(2*n)) ∧
              ∀ᵐ ω ∂X.law, ω ∉ E → Tests X ω e t z n H W (2 ^ (-a)) J B := by
  obtain ⟨c₀, q, s₀, -, -, hs₀, hS⟩ := hS
  obtain ⟨D₀, c, C, -, hc, hC, hD⟩ := hD
  obtain ⟨a₀, s₁, ha₀, hs₁, hR⟩ := hR
  set a := min a₀ (1/4) with ha
  have ha0 : 0 < a := lt_min ha₀ (by norm_num)
  set t₁ := max s₀ s₁ with ht₁
  have h1 : 1 ≤ t₁ := hs₀.trans (le_max_left _ _)
  have hbin := binSum_nonneg
  refine ⟨a, 2 * t₁, 2/c, 50 * (2 + 2 * t₁), 2 * binSum * C + 2 * binSum * (3 * (2 * t₁ + 1)) + 1,
    ha0, min_le_right _ _, by linarith, by positivity, by positivity, by positivity, ?_⟩
  intro S _ X t A ht hA
  have := X.prob
  have ht0 : 0 < t := by linarith
  -- the last level
  obtain ⟨J, hJ₁, hJ₂⟩ := exists_nat_pow_near (x := t / t₁) (y := 2)
    ((one_le_div (by linarith)).2 (by linarith)) one_lt_two
  have hp : ∀ j : ℕ, (0:ℝ) < 2 ^ j := fun j => by positivity
  have hlow : t₁ ≤ t / 2 ^ J := by
    rw [le_div_iff₀ (by linarith)] at hJ₁
    rw [le_div_iff₀ (hp J)]
    linarith
  have hcell : t / 2 ^ J ≤ 2 * t₁ := by
    rw [div_lt_iff₀ (by linarith), pow_succ] at hJ₂
    rw [div_le_iff₀ (hp J)]
    linarith
  have hage : ∀ j ≤ J, t₁ ≤ t / 2 ^ j := fun j hj => hlow.trans
    (div_le_div_of_nonneg_left ht0.le (hp j) (pow_le_pow_right₀ one_le_two hj))
  have hex : ∀ j : ℕ, ∃ b : ℝ, j ≤ J → IsScale X (t / 2 ^ j) b := fun j => by
    by_cases hj : j ≤ J
    · obtain ⟨b, hb, -⟩ := (hS S X _ ((le_max_left _ _).trans (hage j hj))).1
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose B hB using hex
  have hB0 : B 0 = A := by
    have h := hB 0 (Nat.zero_le _)
    rw [pow_zero, div_one] at h
    exact (hS S X t (by linarith [le_max_left s₀ s₁])).1.unique h hA
  have hBp : ∀ j ≤ J, 1 ≤ B j := fun j hj => (hB j hj).1
  have hquot : ∀ i j : ℕ, i ≤ j → t / 2 ^ i / (t / 2 ^ j) = 2 ^ (j - i) := fun i j hij => by
    have h : (2:ℝ) ^ j = 2 ^ (j - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel hij]
    rw [h]
    field_simp
  have hratio := fun i j (hij : i ≤ j) (hj : j ≤ J) =>
    hR S X (t / 2 ^ j) (t / 2 ^ i) (B j) (B i) ((le_max_right _ _).trans (hage j hj))
      (div_le_div_of_nonneg_left ht0.le (hp i) (pow_le_pow_right₀ one_le_two hij))
      (hB j hj) (hB i (hij.trans hj))
  refine ⟨J, B, hB0, hcell, fun e z n he hn => ?_⟩
  set u := t / 2 ^ J with hu
  have hu0 : 0 ≤ u := by positivity
  let E₁ : Set S := {ω | ∃ j ≤ J, ∃ m < 2 ^ j, ∃ k,
    ω ∈ failsAt X (2/c) n z (t / 2 ^ j) (B j) (e + (m + 1 : ℕ) * (t / 2 ^ j)) j k}
  let E₂ : Set S := {ω | ∃ m < 2 ^ J, ∃ k, ω ∈ wild X (cellBound (2 * t₁) n J k) (cellAge e u m)
    (cellAge e u (m+1)) (Finset.Icc (binLo z (B J^2) k) (binHi z (B J^2) k))}
  have hBJ : B J ^ 2 ≤ 2 * t₁ := by
    have h := ((hS S X u ((le_max_left _ _).trans hlow)).2 (B J) (hB J le_rfl)).2
    have := pow_le_pow_left₀ (one_pos.le.trans (hBp J le_rfl)) h 2
    rw [Real.sq_sqrt hu0] at this
    exact this.trans hcell
  have p₁ : X.law.real E₁ ≤ 2 * binSum * C * Real.exp (-(2*n)) :=
    tests_fail X hc hC (fun s b hs hb => (hD S X s b hs hb).1) (u := fun j => t / 2 ^ j)
      (fun j hj => h1.trans (hage j hj)) hB hn he z
  have p₂ := cells_wild X hu0 hcell hBJ hn he z J
  refine ⟨E₁ ∪ E₂, ?_, ?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add p₁ p₂).trans ?_)
    have := Real.exp_pos (-(2*n))
    nlinarith
  filter_upwards [short_piece X, search_event X.clocks.1] with ω hω hg hE
  rw [mem_union, not_or] at hE
  refine ⟨hg.1, he, ht0, hn, by positivity, by positivity, ⟨by positivity, ?_⟩, hBp, ?_, ?_, ?_, ?_⟩
  · exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  · intro i j hij hj
    have h := (hratio i j hij hj).1
    have hj0 := one_pos.trans_le (hBp j hj)
    have h₁ : ((2:ℝ) ^ (j - i)) ^ a ≤ (t / 2 ^ i / (t / 2 ^ j)) ^ a₀ := by
      rw [hquot i j hij]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (min_le_left _ _)
    have h₂ : ((2:ℝ) ^ (-a)) ^ (j - i) * ((2:ℝ) ^ (j - i)) ^ a = 1 := by
      rw [← Real.rpow_natCast (2 ^ (-a)), ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast 2,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      rw [show -a * ((j - i : ℕ):ℝ) + ((j - i : ℕ):ℝ) * a = 0 by ring, Real.rpow_zero]
    have h₃ : ((2:ℝ) ^ (j - i)) ^ a / 2 * B j ≤ B i :=
      (le_div_iff₀ hj0).1 ((div_le_div_of_nonneg_right h₁ two_pos.le).trans h)
    have h₄ : (0:ℝ) < ((2:ℝ) ^ (-a)) ^ (j - i) := by positivity
    calc B j = 2 * (((2:ℝ) ^ (-a)) ^ (j - i) * (((2:ℝ) ^ (j - i)) ^ a / 2 * B j)) := by
          linear_combination (-(B j)) * h₂
      _ ≤ 2 * (((2:ℝ) ^ (-a)) ^ (j - i) * B i) := by gcongr
      _ = _ := by ring
  · intro j hj
    have h := (hratio 0 j (Nat.zero_le _) hj).2
    rw [hquot 0 j (Nat.zero_le _), Nat.sub_zero] at h
    have hj0 := one_pos.trans_le (hBp j hj)
    have h₀ := one_pos.trans_le (hBp 0 (Nat.zero_le _))
    have h₁ := pow_le_pow_left₀ h₀.le ((div_le_iff₀ hj0).1 h) 2
    rwa [mul_pow, Real.sq_sqrt (hp j).le] at h₁
  · intro j hj m hm k hk
    exact hE.1 ⟨j, hj, m, hm, k, hk⟩
  · intro m hm s r hms hsr hr cs x y q hq
    have hBpos := one_pos.trans_le (hBp J le_rfl)
    have hw : ω ∉ wild X (cellBound (2 * t₁) n J (binOf z (B J ^ 2) y)) (cellAge e u m)
        (cellAge e u (m+1)) (Finset.Icc (binLo z (B J^2) (binOf z (B J ^ 2) y))
          (binHi z (B J^2) (binOf z (B J ^ 2) y))) := fun h => hE.2 ⟨m, hm, _, h⟩
    have h := hω _ _ _ _ hw (e + s) (e + r) (by rw [cellAge_coe he hu0]; linarith) (by linarith)
      (by rw [cellAge_coe he hu0]; push_cast; linarith) cs x y q
      (Finset.mem_Icc.2 (mem_bin (pow_pos hBpos 2) y)) hq
    rw [show e + r - (e + s) = r - s by ring] at h
    have hh := height_ge hn J (binOf z (B J ^ 2) y)
    unfold cellBound at h
    exact ⟨h.1.trans_eq (by ring), h.2.trans (by nlinarith)⟩

end TetrominoDeposition.Mix.PathMotion
