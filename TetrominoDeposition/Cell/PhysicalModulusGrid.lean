/-
Le Chen. B09 dyadic time grid on (w, w+D]: level lengths dyLen D j = D / 2^j, bottom fine
level J with t0 <= L_J < 2 t0, grid cell endpoints, and level relation dyLen D (J - k) = 2^k *
dyLen D J.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusEst
public import TetrominoDeposition.Cell.PhysicalModulusPieces
public import TetrominoDeposition.Cell.PhysicalModulusDyadic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalModulus

/-- Length of a dyadic time cell at level j in window (w, w+D]. -/
def dyLen (D : Time) (j : ℕ) : Time := D / ((2 : Time) ^ j)

lemma dyLen_coe (D : Time) (j : ℕ) :
    ((dyLen D j : Time) : ℝ) = (D : ℝ) / (2 : ℝ) ^ j := by
  unfold dyLen
  push_cast
  ring

lemma dyLen_mul_pow (D : Time) (j : ℕ) :
    ((2 : Time) ^ j) * dyLen D j = D := by
  unfold dyLen
  exact mul_div_cancel₀ D (pow_ne_zero j (by norm_num : (2 : Time) ≠ 0))

lemma dyLen_pos {D : Time} (hD : 0 < D) (j : ℕ) : 0 < dyLen D j := by
  unfold dyLen
  exact div_pos hD (pow_pos (by norm_num : (0 : Time) < 2) j)

lemma dyLen_sub (D : Time) {J k : ℕ} (hk : k ≤ J) :
    dyLen D (J - k) = ((2 : Time) ^ k) * dyLen D J := by
  have h2ne : (2 : Time) ≠ 0 := by norm_num
  have hpow : ((2 : Time) ^ J) = ((2 : Time) ^ (J - k)) * ((2 : Time) ^ k) := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  unfold dyLen
  rw [← mul_div_assoc, div_eq_div_iff (pow_ne_zero (J - k) h2ne) (pow_ne_zero J h2ne)]
  calc D * ((2 : Time) ^ J)
      = D * (((2 : Time) ^ (J - k)) * ((2 : Time) ^ k)) := by rw [hpow]
    _ = (((2 : Time) ^ k) * D) * ((2 : Time) ^ (J - k)) := by ring

lemma exists_dyLen_div_lt (D : Time) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ j : ℕ, (D : ℝ) / (2 : ℝ) ^ (j + 1) < t₀ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((D : ℝ) / t₀) (by norm_num : (1 : ℝ) < 2)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hDt : (D : ℝ) < (2 : ℝ) ^ n * t₀ := (div_lt_iff₀ ht₀).mp hn
  have h2n : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) (n + 1)
  refine ⟨n, (div_lt_iff₀ h2n).mpr ?_⟩
  rw [pow_succ]
  have he : t₀ * ((2 : ℝ) ^ n * 2) = ((2 : ℝ) ^ n * t₀) + ((2 : ℝ) ^ n * t₀) := by ring
  rw [he]
  have hpos : 0 < (2 : ℝ) ^ n * t₀ := mul_pos hpow_pos ht₀
  linarith

/-- Bottom fine dyadic level index: smallest J with D / 2^(J+1) < t0. -/
def dyJ (D : Time) (t₀ : ℝ) (ht₀ : 0 < t₀) : ℕ :=
  Nat.find (exists_dyLen_div_lt D ht₀)

lemma dyJ_spec (D : Time) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (D : ℝ) / (2 : ℝ) ^ (dyJ D t₀ ht₀ + 1) < t₀ :=
  Nat.find_spec (exists_dyLen_div_lt D ht₀)

lemma dyJ_bounds (D : Time) {t₀ : ℝ} (ht₀ : 0 < t₀) (htD : t₀ ≤ (D : ℝ)) :
    t₀ ≤ ((dyLen D (dyJ D t₀ ht₀) : Time) : ℝ) ∧
      ((dyLen D (dyJ D t₀ ht₀) : Time) : ℝ) < 2 * t₀ := by
  rw [dyLen_coe]
  have hex := exists_dyLen_div_lt D ht₀
  have hspec : (D : ℝ) / (2 : ℝ) ^ (dyJ D t₀ ht₀ + 1) < t₀ := dyJ_spec D ht₀
  constructor
  · by_cases hJ0 : dyJ D t₀ ht₀ = 0
    · rw [hJ0, pow_zero, div_one]
      exact htD
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hJ0
      have hlt : k < dyJ D t₀ ht₀ := by rw [hk]; omega
      have hmin : ¬ (D : ℝ) / (2 : ℝ) ^ (k + 1) < t₀ :=
        Nat.find_min hex hlt
      rw [hk]
      exact not_lt.mp hmin
  · have heq : (D : ℝ) / (2 : ℝ) ^ (dyJ D t₀ ht₀) =
        2 * ((D : ℝ) / (2 : ℝ) ^ (dyJ D t₀ ht₀ + 1)) := by
      rw [pow_succ]
      field_simp
    rw [heq]
    linarith

/-- Physical start endpoint of dyadic cell (j, m) on (w, w+D]. -/
def gStart (w D : Time) (j m : ℕ) : Time :=
  w + (m : Time) * dyLen D j

/-- Physical end endpoint of dyadic cell (j, m) on (w, w+D]. -/
def gEnd (w D : Time) (j m : ℕ) : Time :=
  w + ((m + 1 : ℕ) : Time) * dyLen D j

lemma gEnd_eq_start_add (w D : Time) (j m : ℕ) :
    gEnd w D j m = gStart w D j m + dyLen D j := by
  unfold gStart gEnd
  push_cast
  ring

lemma gStart_le_gEnd (w D : Time) (j m : ℕ) : gStart w D j m ≤ gEnd w D j m := by
  rw [gEnd_eq_start_add]
  exact le_add_of_nonneg_right bot_le

lemma gEnd_le_window {w D : Time} {j m : ℕ} (hm : m < 2 ^ j) :
    gEnd w D j m ≤ w + D := by
  unfold gEnd
  have hmcast : ((m + 1 : ℕ) : Time) ≤ ((2 : Time) ^ j) := by
    have hm' : ((m + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ j) := by
      have h1 : (m + 1 : ℕ) ≤ 2 ^ j := by omega
      have h2 : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2 ⊢
      linarith
    exact_mod_cast hm'
  have hmul : ((m + 1 : ℕ) : Time) * dyLen D j ≤ ((2 : Time) ^ j) * dyLen D j :=
    mul_le_mul_of_nonneg_right hmcast bot_le
  rw [dyLen_mul_pow] at hmul
  exact add_le_add le_rfl hmul

lemma w_le_gStart (w D : Time) (j m : ℕ) : w ≤ gStart w D j m := by
  unfold gStart
  exact le_add_of_nonneg_right bot_le

/-- Pointwise g a <= h (lvl a) summed over a list is bounded by level sums weighted
by countP of each level. -/
lemma list_sum_le_level_count {α : Type*} (L : List α) (lvl : α → ℕ)
    (g : α → ℝ) (h : ℕ → ℝ) (N : ℕ)
    (hlvl : ∀ a ∈ L, lvl a < N) (hg : ∀ a ∈ L, g a ≤ h (lvl a)) :
    ((L.map g).sum) ≤
      ∑ k ∈ Finset.range N, ((L.countP (fun a => decide (lvl a = k)) : ℕ) : ℝ) * h k := by
  revert hlvl hg
  induction L with
  | nil =>
      intro _hlvl _hg
      simp
  | cons a L ih =>
      intro hlvl hg
      have ha_lvl : lvl a < N := hlvl a (by simp)
      have hka_mem : lvl a ∈ Finset.range N := Finset.mem_range.mpr ha_lvl
      have hIH := ih (fun x hx => hlvl x (by simp [hx])) (fun x hx => hg x (by simp [hx]))
      have hstep_sum : ∀ k ∈ Finset.range N,
          ((List.countP (fun x => decide (lvl x = k)) (a :: L) : ℕ) : ℝ) * h k =
            ((List.countP (fun x => decide (lvl x = k)) L : ℕ) : ℝ) * h k +
              (if k = lvl a then h (lvl a) else 0) := by
        intro k hk
        rw [List.countP_cons]
        simp only [decide_eq_true_eq]
        by_cases hka : lvl a = k
        · subst k
          simp only [ite_true, Nat.cast_add, Nat.cast_one]
          ring
        · have hkne : ¬ k = lvl a := fun h => hka (h.symm)
          rw [ite_eq_right hka, ite_eq_right hkne]
          simp only [add_zero]
      have hsum_rw : (∑ k ∈ Finset.range N,
          ((List.countP (fun x => decide (lvl x = k)) (a :: L) : ℕ) : ℝ) * h k) =
          (∑ k ∈ Finset.range N,
            ((List.countP (fun x => decide (lvl x = k)) L : ℕ) : ℝ) * h k) +
            ∑ k ∈ Finset.range N, (if k = lvl a then h (lvl a) else 0) := by
        rw [Finset.sum_congr rfl hstep_sum, Finset.sum_add_distrib]
      have hdelta : (∑ k ∈ Finset.range N, (if k = lvl a then h (lvl a) else 0)) =
          h (lvl a) := by
        simp [hka_mem]
      rw [hsum_rw, hdelta]
      simp only [List.map_cons, List.sum_cons]
      have hhead := hg a (by simp)
      linarith

end PhysicalModulus

end TetrominoDeposition.Cell
