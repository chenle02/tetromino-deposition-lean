/-
Le Chen. A nearly best continuation over k slabs: where it can be, what it earns, and the slab
with a small displacement and a small reward. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabMesh
public import TetrominoDeposition.Cell.SlabTarget
public import TetrominoDeposition.Cell.PowerSegmentStraight

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.Slab

open Graphical SpatialTest IncrementSupply Traced

variable {n : Counts} {B : Bits} {s : Time} {ℓ k : ℕ} {g : ℝ} {i : ℤ} {x q : ℕ → ℤ}

lemma level_le (s : Time) (ℓ j : ℕ) : level s ℓ j ≤ s := tsub_le_self

lemma level_anti (s : Time) (ℓ : ℕ) {j j' : ℕ} (h : j ≤ j') : level s ℓ j' ≤ level s ℓ j :=
  tsub_le_tsub_left (by exact_mod_cast Nat.mul_le_mul_right ℓ h) s

lemma level_succ (s : Time) (ℓ j : ℕ) : level s ℓ j - (ℓ : Time) = level s ℓ (j+1) := by
  unfold level
  rw [tsub_tsub]; congr 1; push_cast; ring

/-- The first j slabs of a continuation are one path. -/
lemma chain_passage (hn : good n) (h : Chain n B s ℓ k g i x q) :
    ∀ j ≤ k, passage n (marks B) (level s ℓ j) s (x j) i ≠ ⊥ := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [h.1, show level s ℓ 0 = s by simp [level]]
    exact ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0) (passage_stay hn le_rfl))
  | succ j ih =>
    intro hj
    obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.1 (ih (by omega))
    have g := join_bound (b := marks B) hn (level_anti s ℓ j.le_succ) (level_le s ℓ j)
      (x := x (j+1)) (z := x j) (y := i)
    rw [h.2.1 j (by omega), ← hc] at g
    exact ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe (q j + c)) g)

/-- The sites of a continuation are within the reach of the search. -/
lemma chain_near (hn : good n) (h : Chain n B s ℓ k g i x q) {K : ℕ}
    (hK : ¬ chain n (level s ℓ k) K i (Ioc (level s ℓ k) s)) {j : ℕ} (hj : j ≤ k) :
    |x j - i| ≤ 4 * (K:ℤ) := by
  obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.1 (chain_passage hn h j hj)
  refine starts_near hn (level_le s ℓ j) (fun g => hK ?_) hc.symm
  rw [chain_series] at g ⊢
  exact series_widen g (level_anti s ℓ hj) (Ioc_subset_Ioc_left (level_anti s ℓ hj))

/-- The least reward of a nearly best continuation. -/
lemma chain_earns (hn : good n) (h : Chain n B s ℓ k g i x q) {K : ℕ} {m e : ℝ}
    (hK : ¬ chain n (level s ℓ k) K i (Ioc (level s ℓ k) s))
    (hlow : m ≤ flow realStep n (marks B) (level s ℓ k) (initialLine 0) s i)
    (hspace : ∀ z : ℤ, |z - i| ≤ 4 * (K:ℤ) → |rest n (marks B) (level s ℓ k) z -
      rest n (marks B) (level s ℓ k) i| ≤ e) :
    m - 2*e - g ≤ ∑ j ∈ Finset.range k, (q j : ℝ) := by
  have hst := level_le s ℓ k
  obtain ⟨z₀,q₀,hq₀,hle⟩ := flat_start (b := marks B) (i := i) hn hst
  have h₁ := passage_le_flow hn (initialLine 0) hst hq₀
  rw [← rest_eq hn, ← rest_eq hn] at h₁
  have h₂ := abs_le.1 (hspace z₀ (starts_near hn hst hK hq₀))
  have h₃ := abs_le.1 (hspace (x k) (chain_near hn h hK le_rfl))
  have := h.2.2
  linarith

/-- The count over the slabs. -/
theorem good_slab {L δ ζ κ ε v : ℝ} (hk : 1 ≤ k) (hL : 0 < L) (hδ : 0 < δ) (hζ : 0 < ζ)
    (hζ1 : ζ ≤ 1/2) (hκ0 : 0 ≤ κ) (hκ : κ ≤ δ * ζ / 16) (hε : ε = δ * ζ / 100)
    {z r : ℕ → ℝ} {a c : ℕ → ℕ} (hz : ∀ j, 0 ≤ z j)
    (h₁ : ∀ j < k, r j + ζ * z j ≤ L * (v + κ + (a j + 1) * ε))
    (ha : ∑ j ∈ Finset.range k, a j ≤ k) (hc : 4 * ∑ j ∈ Finset.range k, c j ≤ k)
    (h₂ : (v - 4*ε) * (k * L) ≤ ∑ j ∈ Finset.range k, r j) :
    ∃ j < k, c j = 0 ∧ z j ≤ δ * L ∧ r j ≤ (v + δ) * L := by
  by_contra hno
  push Not at hno
  have hε0 : 0 < ε := by rw [hε]; positivity
  have p₁ : 0 < δ * ζ * L := by positivity
  have p₂ : 0 < ζ * L := by positivity
  have each : ∀ j ∈ Finset.range k, δ * ζ * L ≤
      δ * ζ * L * c j + (L * (v + κ + (a j + 1) * ε) - r j) + ζ * L * (κ + (a j + 1) * ε) := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    have b₁ := h₁ j hj
    have b₂ : 0 ≤ ζ * z j := mul_nonneg hζ.le (hz j)
    have b₃ : 0 ≤ κ + (a j + 1) * ε := by positivity
    have b₄ : 0 ≤ ζ * L * (κ + (a j + 1) * ε) := by positivity
    have b₅ : 0 ≤ δ * ζ * L * c j := by positivity
    by_cases c0 : c j = 0
    · by_cases d : z j ≤ δ * L
      · have f := hno j hj c0 d
        have : δ * L ≤ L * (κ + (a j + 1) * ε) := by linarith
        have := mul_le_mul_of_nonneg_left this hζ.le
        nlinarith
      · have : ζ * (δ * L) ≤ ζ * z j := mul_le_mul_of_nonneg_left (not_le.1 d).le hζ.le
        nlinarith
    · have : (1:ℝ) ≤ c j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 c0
      have := mul_le_mul_of_nonneg_left this p₁.le
      linarith
  have sum := Finset.sum_le_sum each
  have ha' : ∑ j ∈ Finset.range k, (a j : ℝ) ≤ k := by exact_mod_cast ha
  have hc' : 4 * ∑ j ∈ Finset.range k, (c j : ℝ) ≤ k := by exact_mod_cast hc
  have e₁ : ∑ j ∈ Finset.range k, (δ * ζ * L * c j + (L * (v + κ + (a j + 1) * ε) - r j) +
      ζ * L * (κ + (a j + 1) * ε)) = δ * ζ * L * ∑ j ∈ Finset.range k, (c j : ℝ) +
      (k * (L * (v + κ + ε)) + L * ε * ∑ j ∈ Finset.range k, (a j : ℝ) -
        ∑ j ∈ Finset.range k, r j) +
      (k * (ζ * L * (κ + ε)) + ζ * L * ε * ∑ j ∈ Finset.range k, (a j : ℝ)) := by
    simp only [Finset.mul_sum]
    rw [show (k:ℝ) * (L * (v + κ + ε)) = ∑ _j ∈ Finset.range k, L * (v + κ + ε) by simp,
      show (k:ℝ) * (ζ * L * (κ + ε)) = ∑ _j ∈ Finset.range k, ζ * L * (κ + ε) by simp]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e₁, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have s₁ := mul_le_mul_of_nonneg_left ha' (show 0 ≤ L * ε by positivity)
  have s₂ := mul_le_mul_of_nonneg_left ha' (show 0 ≤ ζ * L * ε by positivity)
  have s₃ := mul_le_mul_of_nonneg_left hc' p₁.le
  have s₄ : k * L * κ ≤ k * L * (δ * ζ / 16) := by gcongr
  have s₅ : ζ * (k * L * κ + 2 * (k * L * ε)) ≤ 1/2 * (k * L * κ + 2 * (k * L * ε)) := by
    have : 0 ≤ k * L * κ + 2 * (k * L * ε) := by positivity
    gcongr
  have s₆ : k * L * ε = k * L * (δ * ζ) / 100 := by rw [hε]; ring
  have s₇ : 0 < k * L * (δ * ζ) := by positivity
  nlinarith

end TetrominoDeposition.Cell.Slab
