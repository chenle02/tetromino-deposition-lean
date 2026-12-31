/-
Le Chen. ListCount: bounding the number of centre changes and
the size of each change from the total variation of `z`.
-/
module

public import TetrominoDeposition.Speed.ListCount.FirstClause

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Speed
namespace ListCount

/-- Step indices `i < k - 1` where `f` changes its value. -/
def changes (k : ℕ) (f : ℕ → ℤ) : Finset ℕ :=
  (range (k - 1)).filter (fun i => f (i + 1) ≠ f i)

lemma mem_changes {k : ℕ} {f : ℕ → ℤ} {i : ℕ} :
    i ∈ changes k f ↔ i < k - 1 ∧ f (i + 1) ≠ f i := by
  simp [changes]

/-- If `f` has no change in `[a, b)` and `b ≤ k - 1`, then `f b = f a`. -/
lemma eq_of_no_changes {k : ℕ} {f : ℕ → ℤ} {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ k - 1) (hno : ∀ t, a ≤ t → t < b → t ∉ changes k f) : f b = f a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
      have hbk : b < k - 1 := by omega
      have hnot : b ∉ changes k f := hno b hab (by omega)
      have hstep : f (b + 1) = f b := by
        have h := (mem_changes (k := k) (f := f) (i := b)).not.mp hnot
        simp only [not_and] at h
        exact of_not_not (fun hne => h hbk hne)
      rw [hstep]
      exact ih (by omega) (fun t hat htb => hno t hat (by omega))

/-- Change indices of `ch` strictly below `i`. -/
def prevChanges (ch : Finset ℕ) (i : ℕ) : Finset ℕ :=
  ch.filter (fun j => j < i)

/-- Lower endpoint (in `z`-indexing) of the stretch leading up to change `i`:
one plus the previous change index, or `0` for the first change. -/
def anchor (ch : Finset ℕ) (i : ℕ) : ℕ :=
  if h : (prevChanges ch i).Nonempty then (prevChanges ch i).max' h + 1 else 0

lemma anchor_le (ch : Finset ℕ) (i : ℕ) : anchor ch i ≤ i := by
  unfold anchor
  split_ifs with h
  · have hm : (prevChanges ch i).max' h ∈ prevChanges ch i := Finset.max'_mem _ _
    have hlt : (prevChanges ch i).max' h < i := (Finset.mem_filter.mp hm).2
    omega
  · omega

lemma anchor_not_mem {ch : Finset ℕ} {i : ℕ} :
    ∀ t, anchor ch i ≤ t → t < i → t ∉ ch := by
  unfold anchor
  split_ifs with h
  · intro t ht hti htc
    have htp : t ∈ prevChanges ch i := by simp [prevChanges, htc, hti]
    have hle : t ≤ (prevChanges ch i).max' h := Finset.le_max' _ t htp
    omega
  · intro t ht hti htc
    exact h ⟨t, by simp [prevChanges, htc, hti]⟩

lemma succ_le_anchor_of_mem {ch : Finset ℕ} {i j : ℕ} (hi : i ∈ ch) (hij : i < j) :
    i + 1 ≤ anchor ch j := by
  have hmem : i ∈ prevChanges ch j := by simp [prevChanges, hi, hij]
  have hne : (prevChanges ch j).Nonempty := ⟨i, hmem⟩
  have hmax : i ≤ (prevChanges ch j).max' hne := Finset.le_max' _ i hmem
  simp only [anchor, dite_eq_left hne]
  omega

lemma interval_pairwise_disjoint {ch : Finset ℕ} :
    (ch : Set ℕ).PairwiseDisjoint (fun i => Ico (anchor ch i) (i + 1)) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro t ht1 ht2
  simp only [Finset.mem_Ico] at ht1 ht2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := succ_le_anchor_of_mem hi hlt
    omega
  · have h := succ_le_anchor_of_mem hj hgt
    omega

lemma abs_sub_le_sum_Ico (z : ℕ → ℝ) {u n : ℕ} (hun : u ≤ n) :
    |z n - z u| ≤ ∑ t ∈ Ico u n, |z (t + 1) - z t| := by
  induction n, hun using Nat.le_induction with
  | base => simp
  | succ n hun ih =>
      rw [Finset.sum_Ico_succ_top hun]
      have htri := abs_sub_le (z (n + 1)) (z n) (z u)
      linarith

/-- Distance from `z` to the anchor centre is at most `ρ / 2`. -/
lemma anchor_dist_le_half {ρ : ℝ} (hρ : 0 < ρ) {z : ℕ → ℝ} (hz0 : z 0 = 0)
    {k : ℕ} (i : ℕ) :
    |z (anchor (changes k (follow ρ z)) i) -
      ρ * (follow ρ z (anchor (changes k (follow ρ z)) i) : ℝ)| ≤ ρ / 2 := by
  unfold anchor
  split_ifs with h
  · have hp_mem : (prevChanges (changes k (follow ρ z)) i).max' h ∈
        changes k (follow ρ z) := by
      have hm : (prevChanges (changes k (follow ρ z)) i).max' h ∈
          prevChanges (changes k (follow ρ z)) i := Finset.max'_mem _ _
      exact (Finset.mem_filter.mp hm).1
    exact abs_sub_follow_le_half_of_change hρ z ((mem_changes.mp hp_mem).2)
  · simp only [follow, hz0, Int.cast_zero, mul_zero, sub_zero, abs_zero]
    linarith

/-- For `f = follow ρ z`, the stretch leading to change `i` has path variation
exceeding `ρ / 2`. -/
lemma interval_var_gt {ρ : ℝ} (hρ : 0 < ρ) {z : ℕ → ℝ} (hz0 : z 0 = 0) {k : ℕ}
    {i : ℕ} (hi : i ∈ changes k (follow ρ z)) :
    ρ / 2 < ∑ t ∈ Ico (anchor (changes k (follow ρ z)) i) (i + 1),
      |z (t + 1) - z t| := by
  have hik : i < k - 1 := (mem_changes.mp hi).1
  have hui : anchor (changes k (follow ρ z)) i ≤ i := anchor_le _ _
  have hconst : follow ρ z i =
      follow ρ z (anchor (changes k (follow ρ z)) i) :=
    eq_of_no_changes hui (by omega) anchor_not_mem
  have hanch := anchor_dist_le_half hρ hz0 (k := k) i
  have htest := test_lt_of_change z (mem_changes.mp hi).2
  rw [hconst] at htest
  have htri := abs_sub_le (z (i + 1))
    (z (anchor (changes k (follow ρ z)) i))
    (ρ * (follow ρ z (anchor (changes k (follow ρ z)) i) : ℝ))
  have hmove := abs_sub_le_sum_Ico z
    (show anchor (changes k (follow ρ z)) i ≤ i + 1 by omega)
  linarith

/-- Sum of the stretch variations is bounded by the total variation `V`. -/
lemma sum_interval_var_le {ρ : ℝ} {z : ℕ → ℝ} {k : ℕ} {V : ℝ}
    (hvar : (∑ i ∈ range (k - 1), |z (i + 1) - z i|) ≤ V) :
    (∑ i ∈ changes k (follow ρ z), ∑ t ∈ Ico (anchor (changes k (follow ρ z)) i) (i + 1),
      |z (t + 1) - z t|) ≤ V := by
  have h1 : (∑ i ∈ changes k (follow ρ z),
        ∑ t ∈ Ico (anchor (changes k (follow ρ z)) i) (i + 1), |z (t + 1) - z t|) =
      ∑ t ∈ (changes k (follow ρ z)).biUnion
        (fun i => Ico (anchor (changes k (follow ρ z)) i) (i + 1)), |z (t + 1) - z t| :=
    (Finset.sum_biUnion interval_pairwise_disjoint).symm
  have hsub : (changes k (follow ρ z)).biUnion
      (fun i => Ico (anchor (changes k (follow ρ z)) i) (i + 1)) ⊆ range (k - 1) := by
    intro t ht
    simp only [Finset.mem_biUnion] at ht
    obtain ⟨i, hi, hti⟩ := ht
    have hik : i < k - 1 := (mem_changes.mp hi).1
    simp only [Finset.mem_Ico] at hti
    simp only [Finset.mem_range]
    omega
  rw [h1]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => abs_nonneg _))
    hvar

/-- Number of centre changes is bounded by `2 V / ρ`. -/
lemma changes_card_le {ρ : ℝ} (hρ : 0 < ρ) {z : ℕ → ℝ} (hz0 : z 0 = 0) {k : ℕ}
    {V : ℝ} (hvar : (∑ i ∈ range (k - 1), |z (i + 1) - z i|) ≤ V) :
    ((changes k (follow ρ z)).card : ℝ) ≤ 2 * V / ρ := by
  have hlow : ∑ _i ∈ changes k (follow ρ z), ρ / 2 ≤
      ∑ i ∈ changes k (follow ρ z), ∑ t ∈ Ico
        (anchor (changes k (follow ρ z)) i) (i + 1), |z (t + 1) - z t| := by
    apply Finset.sum_le_sum
    intro i hi
    exact (interval_var_gt hρ hz0 hi).le
  have hsum := sum_interval_var_le (ρ := ρ) (z := z) (V := V) hvar
  rw [Finset.sum_const, nsmul_eq_mul] at hlow
  rw [le_div_iff₀ hρ]
  nlinarith

/-- Path variation on the stretch leading to `i` is at most `V`. -/
lemma interval_var_le_V {z : ℕ → ℝ} {k : ℕ} {V : ℝ}
    (hvar : (∑ i ∈ range (k - 1), |z (i + 1) - z i|) ≤ V)
    {i : ℕ} (hi : i ∈ changes k (follow ρ z)) :
    (∑ t ∈ Ico (anchor (changes k (follow ρ z)) i) (i + 1), |z (t + 1) - z t|) ≤ V := by
  have hsub := sum_interval_var_le (ρ := ρ) (z := z) (V := V) hvar
  have hsingle := Finset.single_le_sum (s := changes k (follow ρ z))
    (f := fun j => ∑ t ∈ Ico (anchor (changes k (follow ρ z)) j) (j + 1), |z (t + 1) - z t|)
    (fun j _ => Finset.sum_nonneg (fun t _ => abs_nonneg _)) hi
  linarith

/-- Real size of a jump at a change step, bounded by `1 + V / ρ`. -/
lemma jump_abs_le_real {ρ : ℝ} (hρ : 0 < ρ) {z : ℕ → ℝ} (hz0 : z 0 = 0) {k : ℕ}
    {V : ℝ} (hvar : (∑ i ∈ range (k - 1), |z (i + 1) - z i|) ≤ V)
    {i : ℕ} (hi : i ∈ changes k (follow ρ z)) :
    |(follow ρ z (i + 1) : ℝ) - (follow ρ z i : ℝ)| ≤ 1 + V / ρ := by
  have hui : anchor (changes k (follow ρ z)) i ≤ i := anchor_le _ _
  have hik : i < k - 1 := (mem_changes.mp hi).1
  have hconst : follow ρ z i =
      follow ρ z (anchor (changes k (follow ρ z)) i) :=
    eq_of_no_changes hui (by omega) anchor_not_mem
  have hanch := anchor_dist_le_half hρ hz0 (k := k) i
  rw [← hconst] at hanch
  have hnew : |ρ * (follow ρ z (i + 1) : ℝ) - z (i + 1)| ≤ ρ / 2 := by
    have h := abs_sub_follow_le_half_of_change hρ z (mem_changes.mp hi).2
    rw [abs_sub_comm]
    exact h
  have hmove : |z (i + 1) - z (anchor (changes k (follow ρ z)) i)| ≤
      ∑ t ∈ Ico (anchor (changes k (follow ρ z)) i) (i + 1), |z (t + 1) - z t| :=
    abs_sub_le_sum_Ico z (by omega)
  have hV_u := interval_var_le_V (z := z) hvar hi
  have heq : ρ * ((follow ρ z (i + 1) : ℝ) - (follow ρ z i : ℝ)) =
      (ρ * (follow ρ z (i + 1) : ℝ) - z (i + 1)) +
        (z (i + 1) - z (anchor (changes k (follow ρ z)) i)) +
        (z (anchor (changes k (follow ρ z)) i) - ρ * (follow ρ z i : ℝ)) := by ring
  have habs1 := abs_add_le
    ((ρ * (follow ρ z (i + 1) : ℝ) - z (i + 1)) +
      (z (i + 1) - z (anchor (changes k (follow ρ z)) i)))
    (z (anchor (changes k (follow ρ z)) i) - ρ * (follow ρ z i : ℝ))
  have habs2 := abs_add_le (ρ * (follow ρ z (i + 1) : ℝ) - z (i + 1))
    (z (i + 1) - z (anchor (changes k (follow ρ z)) i))
  rw [← heq, abs_mul, abs_of_pos hρ] at habs1
  have hbound : |(follow ρ z (i + 1) : ℝ) - (follow ρ z i : ℝ)| ≤ (ρ + V) / ρ := by
    apply (le_div_iff₀ hρ).mpr
    linarith
  have heqdiv : (ρ + V) / ρ = 1 + V / ρ := by field_simp
  linarith

end ListCount
end TetrominoDeposition.Speed
