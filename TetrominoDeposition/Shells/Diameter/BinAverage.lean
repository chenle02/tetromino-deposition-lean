/-
Le Chen. A simultaneous bound on displacement and negative panel costs. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.BinWeight
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Diameter

private lemma bin_half {m : ℕ} {f : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hn : ∀ j < m, 0 ≤ f j) (hs : (∑ j ∈ Finset.range m, f j) ≤ L*m) :
    ∃ J : Finset ℕ, J ⊆ Finset.range m ∧ m ≤ 2*J.card ∧ ∀ j ∈ J, f j ≤ 2*L := by
  let J := (Finset.range m).filter fun j => f j ≤ 2*L
  let R := Finset.range m \ J
  have hJ : J ⊆ Finset.range m := Finset.filter_subset _ _
  have he : R.card + J.card = m := by
    unfold R
    rw [Finset.card_sdiff_add_card_eq_card hJ,Finset.card_range]
  have hR : (∑ _j ∈ R, 2*L) ≤ L*m := by
    refine (Finset.sum_le_sum (g := f) ?_).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun j hj _ => hn j (Finset.mem_range.mp hj))).trans hs)
    intro j hj
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hj
    exact le_of_not_gt fun ht => h' (Finset.mem_filter.mpr ⟨h,ht.le⟩)
  rw [Finset.sum_const,nsmul_eq_mul] at hR
  have hu : (2:ℝ)*R.card ≤ m := le_of_mul_le_mul_left (by linarith only [hR]) hL
  have hv : 2*R.card ≤ m := by exact_mod_cast hu
  exact ⟨J,hJ,by omega,fun _ hj => (Finset.mem_filter.mp hj).2⟩

lemma bin_average {m : ℕ} {K : ℝ} {d c e : ℕ → ℝ}
    (hK : 0 < K) (hd : ∀ j < m, 0 ≤ d j) (he : ∀ j < m, 0 ≤ e j)
    (hp : ∀ j < m, d j / 2 - e j ≤ c j)
    (hc : (∑ j ∈ Finset.range m, c j) ≤ m)
    (hs : (∑ j ∈ Finset.range m, e j) ≤ K*m + (1/8)*∑ j ∈ Finset.range m, (d j + 1)) :
    ∃ J : Finset ℕ, J ⊆ Finset.range m ∧ m ≤ 2*J.card ∧
      ∀ j ∈ J, d j ≤ 2*(4*K+4) ∧ -(2*(4*K+4)) ≤ c j := by
  have hsum := (Finset.sum_le_sum (s := Finset.range m)
    (fun j hj => hp j (Finset.mem_range.mp hj))).trans hc
  rw [Finset.sum_sub_distrib,← Finset.sum_div] at hsum
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hs
  have hu : (∑ j ∈ Finset.range m, (d j + e j)) ≤ (4*K+4)*m := by
    rw [Finset.sum_add_distrib]
    linarith only [hs,hsum,Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨J,hJ,hr,hg⟩ := bin_half (by positivity : 0 < 4*K+4)
    (fun j hj => add_nonneg (hd j hj) (he j hj)) hu
  refine ⟨J,hJ,hr,fun j hj => ?_⟩
  have hj' := Finset.mem_range.mp (hJ hj)
  exact ⟨(le_add_of_nonneg_right (he j hj')).trans (hg j hj),
    by linarith only [hd j hj',hp j hj',hg j hj]⟩

end TetrominoDeposition.Shells.Diameter
