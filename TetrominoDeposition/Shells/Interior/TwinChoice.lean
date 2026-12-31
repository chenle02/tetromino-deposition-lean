/-
Le Chen. At least half the panels have a small bin step and small losses in both copies.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab spliceFace splicePanel)
open Variables (Scales)

variable {m : ℕ}

lemma twin_half {f : ℕ → ℝ} (hn : ∀ j < m, 0 ≤ f j)
    (hs : (∑ j ∈ Finset.range m, f j) ≤ (m:ℝ)/2) :
    ∃ J : Finset ℕ, J ⊆ Finset.range m ∧ m ≤ 2*J.card ∧ ∀ j ∈ J, f j ≤ 1 := by
  let J := (Finset.range m).filter (fun j => f j ≤ 1)
  let R := Finset.range m \ J
  have hJ : J ⊆ Finset.range m := Finset.filter_subset _ _
  have he : R.card + J.card = m := by
    unfold R
    rw [Finset.card_sdiff_add_card_eq_card hJ,Finset.card_range]
  have hR : (∑ _ ∈ R, (1:ℝ)) ≤ m/2 := by
    refine (Finset.sum_le_sum (g := f) ?_).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun i hi _ => hn i (Finset.mem_range.mp hi))).trans hs)
    intro j hj
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hj
    exact le_of_not_gt fun h => hb (Finset.mem_filter.mpr ⟨ha,h.le⟩)
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at hR
  have hr : (2:ℝ)*R.card ≤ m := by linarith only [hR]
  have hr' : 2*R.card ≤ m := by exact_mod_cast hr
  exact ⟨J,hJ,by omega,fun j hj => (Finset.mem_filter.mp hj).2⟩

lemma twin_choice {U B : ℝ} {b : ℕ → ℤ} {f g : ℕ → ℝ} (hU : 0 < U) (hB : 0 < B)
    (hv : variation m b ≤ U*m) (hf : ∀ j < m, 0 ≤ f j) (hg : ∀ j < m, 0 ≤ g j)
    (hs : (∑ j ∈ Finset.range m, f j) ≤ m/8*B)
    (ht : (∑ j ∈ Finset.range m, g j) ≤ m/8*B) :
    ∃ J : Finset ℕ, J ⊆ Finset.range m ∧ m ≤ 2*J.card ∧
      ∀ j ∈ J, jumpSize b j ≤ 4*U ∧ f j ≤ B ∧ g j ≤ B := by
  have hd (j) : 0 ≤ jumpSize b j := abs_nonneg _
  have h₀ : 0 < 4*U := by positivity
  let A j := jumpSize b j / (4*U) + f j / B + g j / B
  have ha j (hj : j < m) : 0 ≤ A j := add_nonneg (add_nonneg (div_nonneg (hd _) h₀.le)
    (div_nonneg (hf j hj) hB.le)) (div_nonneg (hg j hj) hB.le)
  have hc : (∑ j ∈ Finset.range m, A j) ≤ (m:ℝ)/2 := by
    unfold A
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_div,
      ← Finset.sum_div,← Finset.sum_div]
    have hu : variation m b/(4*U) ≤ (m:ℝ)/4 := (div_le_iff₀ h₀).mpr (by linarith only [hv])
    unfold variation at hu
    linarith only [hu,(div_le_iff₀ hB).mpr hs,(div_le_iff₀ hB).mpr ht]
  obtain ⟨J,hJ,hm,h⟩ := twin_half ha hc
  refine ⟨J,hJ,hm,fun j hj => ?_⟩
  have hj' := Finset.mem_range.mp (hJ hj)
  have hj₀ := div_nonneg (hd j) h₀.le
  have hj₁ := div_nonneg (hf _ hj') hB.le
  have hj₂ := div_nonneg (hg _ hj') hB.le
  have hh := h j hj
  unfold A at hh
  exact ⟨(div_le_one h₀).mp (by linarith only [hh,hj₁,hj₂]),
    (div_le_one hB).mp (by linarith only [hh,hj₀,hj₂]),
    (div_le_one hB).mp (by linarith only [hh,hj₀,hj₁])⟩

end TetrominoDeposition.Shells.Interior
