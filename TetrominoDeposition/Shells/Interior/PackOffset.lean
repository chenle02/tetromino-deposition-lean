/-
Le Chen. Pick a single offset for all unit-spaced quantiles. Book, Chapter 16.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

open MeasureTheory

namespace Pack

variable {F : ℝ → ℝ} {k : ℕ}

lemma offset (hi : Integrable F) (k : ℕ) :
    ∃ t ∈ Ioo (0:ℝ) 1, (∑ j : Fin k, F (t+j)) ≤ ∫ u in (0:ℝ)..(k:ℝ), F u := by
  let c := ∫ u in (0:ℝ)..(k:ℝ), F u
  let f (j : ℕ) := fun t : ℝ => F (t+j)
  let g := fun t : ℝ => ∑ j : Fin k, f j t
  have hf (j : ℕ) : IntervalIntegrable (f j) volume 0 1 := by
    have h := (hi.intervalIntegrable (a := (j:ℝ)) (b := 1+j)).comp_add_right j
    simpa [f] using h
  have hg : IntervalIntegrable g volume 0 1 := by
    have h := IntervalIntegrable.sum Finset.univ
      (f := fun j : Fin k => f j) (fun j _ => hf j)
    have he : g = ∑ j : Fin k, f j := by ext t; simp [g]
    exact he.symm ▸ h
  have he : (∫ t in (0:ℝ)..1, g t) = c := by
    unfold g
    rw [intervalIntegral.integral_finsetSum (f := fun j : Fin k => f j) (fun j _ => hf j),
      Fin.sum_univ_eq_sum_range (fun j => ∫ t in (0:ℝ)..1, f j t)]
    have hs := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j : ℕ => (j:ℝ)) (n := k) fun _ _ => hi.intervalIntegrable
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] at hs
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hs
    simp only [f,intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ)]
  by_contra! h
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hg.sub (intervalIntegrable_const (c := c))) (fun t ht => sub_pos.mpr (h t ht))
    zero_lt_one
  rw [intervalIntegral.integral_sub hg intervalIntegrable_const,he,
    intervalIntegral.integral_const,sub_zero,one_smul,sub_self] at hpos
  exact lt_irrefl _ hpos

lemma offset_mem {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (i : Fin k) :
    t + (i:ℕ) ∈ Ioc (0:ℝ) k := by
  have h : (i:ℝ) + 1 ≤ (k:ℝ) := by exact_mod_cast i.isLt
  exact ⟨add_pos_of_pos_of_nonneg ht.1 (Nat.cast_nonneg _),by linarith only [h,ht.2]⟩

end Pack

end TetrominoDeposition.Shells.Interior
