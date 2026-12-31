/-
Le Chen. Rounding the sites of a path that moves little inside each segment: one of 9^(J+1)
coded sequences of sites holds the path within twice the allowed motion in every segment.
Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRateSegments

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Extra

open Graphical Competition

/-! ### The pairs of a path -/

variable {W : List (Letter × ℕ)} {J : ℕ}

lemma segSites_top (h : Profile ℝ) (y : ℤ) (hJ : ∀ a ∈ W, a.2 ≤ J) :
    (y, J) ∈ segSites W h y J := by
  cases W with
  | nil => simp [segSites]
  | cons zj W =>
    simp only [segSites, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    exact Or.inl ⟨J, ⟨Nat.lt_succ_self J, hJ zj (by simp)⟩, rfl⟩

lemma segSites_le (sorted : W.Pairwise fun a b => b.2 ≤ a.2) (h : Profile ℝ) (y : ℤ)
    (hJ : ∀ a ∈ W, a.2 ≤ J) : ∀ p ∈ segSites W h y J, p.2 ≤ J := by
  induction W generalizing y J with
  | nil =>
    intro p hp
    simp only [segSites, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    exact Nat.lt_succ_iff.mp hj
  | cons zj W ih =>
    intro p hp
    rw [List.pairwise_cons] at sorted
    simp only [segSites, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hp
    rcases hp with ⟨j, ⟨hj, -⟩, rfl⟩ | hp
    · exact Nat.lt_succ_iff.mp hj
    · exact (ih sorted.2 _ sorted.1 p hp).trans (hJ zj (by simp))

lemma segSites_cov (sorted : W.Pairwise fun a b => b.2 ≤ a.2) (h : Profile ℝ) (y : ℤ) :
    ∀ j ≤ J, ∃ i, (i, j) ∈ segSites W h y J := by
  induction W generalizing y J with
  | nil =>
    intro j hj
    exact ⟨y, by simpa [segSites] using hj⟩
  | cons zj W ih =>
    intro j hj
    rw [List.pairwise_cons] at sorted
    simp only [segSites, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    by_cases c : zj.2 ≤ j
    · exact ⟨y, Or.inl ⟨j, ⟨Nat.lt_succ_of_le hj, c⟩, rfl⟩⟩
    · obtain ⟨i, hi⟩ := ih sorted.2 (J := zj.2) _ j (not_le.mp c).le
      exact ⟨i, Or.inr hi⟩

lemma segSites_adj (h : Profile ℝ) (y : ℤ) :
    ∀ j, 1 ≤ j → j ≤ J → ∃ i i', (i, j) ∈ segSites W h y J ∧ (i', j - 1) ∈ segSites W h y J ∧
      |i - i'| ≤ 1 := by
  induction W generalizing y J with
  | nil =>
    intro j _ hj
    refine ⟨y, y, ?_, ?_, by simp⟩
    · simpa [segSites] using hj
    · simp only [segSites, List.mem_map, List.mem_range]
      exact ⟨j - 1, by omega, rfl⟩
  | cons zj W ih =>
    intro j h1 hj
    simp only [segSites, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    by_cases c : zj.2 < j
    · exact ⟨y, y, Or.inl ⟨j, ⟨Nat.lt_succ_of_le hj, c.le⟩, rfl⟩,
        Or.inl ⟨j - 1, ⟨by omega, by omega⟩, rfl⟩, by simp⟩
    · obtain ⟨i, i', a, b, e⟩ := ih (J := zj.2) _ j h1 (not_lt.mp c)
      exact ⟨i, i', Or.inr a, Or.inr b, e⟩

/-! ### Coded sequences of sites -/

/-- The steps of a code, zero beyond J. -/
def cOf (f : Fin (J + 1) → Fin 9) (i : ℕ) : ℤ :=
  if h : i < J + 1 then ((f ⟨i, h⟩ : ℕ) : ℤ) - 4 else 0

/-- The sequence of sites of a code: multiples of w₀ from y. -/
def decode (y : ℤ) (w₀ : ℕ) (f : Fin (J + 1) → Fin 9) (j : ℕ) : ℤ :=
  y + w₀ * ∑ i ∈ Finset.Ico j (J + 1), cOf f i

lemma tele (b : ℕ → ℤ) (j : ℕ) : ∀ n, j ≤ n →
    ∑ i ∈ Finset.Ico j n, (b i - b (i + 1)) = b j - b n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; ring

/-- A list of pairs (site, segment) that starts at y in the segment J, visits
every segment, joins adjacent segments, and moves at most w₀ inside each
segment, lies within 2 w₀ of a coded sequence. -/
lemma round_exists {S : List (ℤ × ℕ)} {w₀ : ℕ} (hw : 1 ≤ w₀) (y : ℤ)
    (top : (y, J) ∈ S) (cov : ∀ j ≤ J, ∃ i, (i, j) ∈ S)
    (adj : ∀ j, 1 ≤ j → j ≤ J → ∃ i i', (i, j) ∈ S ∧ (i', j - 1) ∈ S ∧ |i - i'| ≤ 1)
    (conf : ∀ p ∈ S, ∀ p' ∈ S, p.2 = p'.2 → |p.1 - p'.1| ≤ w₀)
    (rng : ∀ p ∈ S, p.2 ≤ J) :
    ∃ f : Fin (J + 1) → Fin 9, ∀ p ∈ S,
      p.1 ∈ Finset.Icc (decode y w₀ f p.2 - (2 * w₀ : ℕ)) (decode y w₀ f p.2 + (2 * w₀ : ℕ)) := by
  have hw' : (0 : ℤ) < w₀ := by exact_mod_cast hw
  have hw1 : (1 : ℤ) ≤ w₀ := by exact_mod_cast hw
  have ex : ∀ j, ∃ i, j ≤ J → (i, j) ∈ S := by
    intro j
    by_cases hj : j ≤ J
    · obtain ⟨i, hi⟩ := cov j hj
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun g => absurd g hj⟩
  choose σ hσ using ex
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℤ, b = fun j => if j ≤ J then (σ j - y) / w₀ else 0 := ⟨_, rfl⟩
  have fl : ∀ j ≤ J, (w₀ : ℤ) * b j ≤ σ j - y ∧ σ j - y < w₀ * b j + w₀ := by
    intro j hj
    rw [hb]
    simp only [hj, ↓reduceIte]
    exact ⟨Int.mul_ediv_self_le hw'.ne', Int.lt_mul_ediv_self_add hw'⟩
  have bz : b (J + 1) = 0 := by rw [hb]; simp
  have near : ∀ p ∈ S, |p.1 - σ p.2| ≤ w₀ := fun p hp =>
    conf p hp (σ p.2, p.2) (hσ _ (rng p hp)) rfl
  have topb : -1 ≤ b J ∧ b J ≤ 1 := by
    have n := abs_le.mp (near (y, J) top)
    obtain ⟨A, B⟩ := fl J le_rfl
    simp only at n
    constructor
    · have : (w₀ : ℤ) * (-2) < w₀ * b J := by linarith only [n.1, n.2, A, B]
      have := lt_of_mul_lt_mul_left this hw'.le
      omega
    · have : (w₀ : ℤ) * b J < w₀ * 2 := by linarith only [n.1, n.2, A, B, hw']
      have := lt_of_mul_lt_mul_left this hw'.le
      omega
  have step : ∀ j, 1 ≤ j → j ≤ J → -4 ≤ b (j - 1) - b j ∧ b (j - 1) - b j ≤ 4 := by
    intro j h1 hj
    obtain ⟨i, i', hi, hi', e⟩ := adj j h1 hj
    have n1 := abs_le.mp (near (i, j) hi)
    have n2 := abs_le.mp (near (i', j - 1) hi')
    have e' := abs_le.mp e
    obtain ⟨A, B⟩ := fl j hj
    obtain ⟨A', B'⟩ := fl (j - 1) (by omega)
    simp only at n1 n2
    constructor
    · have : (w₀ : ℤ) * b j < w₀ * (b (j - 1) + 4) := by
        rw [mul_add]
        linarith only [n1.1, n1.2, n2.1, n2.2, e'.1, e'.2, A, B, A', B', hw1]
      have := lt_of_mul_lt_mul_left this hw'.le
      omega
    · have : (w₀ : ℤ) * b (j - 1) < w₀ * (b j + 4) := by
        rw [mul_add]
        linarith only [n1.1, n1.2, n2.1, n2.2, e'.1, e'.2, A, B, A', B', hw1]
      have := lt_of_mul_lt_mul_left this hw'.le
      omega
  have cb : ∀ i, i < J + 1 → -4 ≤ b i - b (i + 1) ∧ b i - b (i + 1) ≤ 4 := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with g | g
    · have := step (i + 1) (by omega) (by omega)
      simpa using this
    · subst g
      rw [bz]
      omega
  let f : Fin (J + 1) → Fin 9 := fun i =>
    ⟨(b i - b (i + 1) + 4).toNat, by have := cb i i.2; omega⟩
  have cf : ∀ i, i < J + 1 → cOf f i = b i - b (i + 1) := by
    intro i hi
    have := cb i hi
    simp only [cOf, hi, ↓reduceDIte, f]
    omega
  have dec : ∀ j ≤ J, decode y w₀ f j = y + w₀ * b j := by
    intro j hj
    unfold decode
    rw [Finset.sum_congr rfl fun i hi => cf i (Finset.mem_Ico.mp hi).2, tele b j (J + 1) (by omega),
      bz, sub_zero]
  refine ⟨f, fun p hp => ?_⟩
  have hj := rng p hp
  obtain ⟨A, B⟩ := fl p.2 hj
  have n := abs_le.mp (near p hp)
  rw [Finset.mem_Icc, dec p.2 hj]
  push_cast
  constructor <;> linarith only [n.1, n.2, A, B]

end TetrominoDeposition.Cell.Extra
