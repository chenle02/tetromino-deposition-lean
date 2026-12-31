/-
Le Chen. Proof of `FractionLimits`, step 4: finitely many sums of increments of the noise are
linear functions of the increments on one common grid of sites and times.
-/
module

public import TetrominoDeposition.Mix.CentredNoise
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Frac

open Graphical (Counts Time)

variable {σ : ℕ → Time} {J : Finset ℤ} {M : ℕ} {f : Noise → ℝ}

/-- The increment of the noise w over the cell p of the grid: the site p.1 and the step p.2. -/
def step (σ : ℕ → Time) (w : Noise) (p : ℤ × ℕ) : ℝ := w p.1 (σ (p.2+1)) - w p.1 (σ p.2)

/-- f is a linear function of the increments over the cells of a finite grid. -/
def OnGrid (σ : ℕ → Time) (J : Finset ℤ) (M : ℕ) (f : Noise → ℝ) : Prop :=
  ∃ c : ℤ × ℕ → ℝ, ∀ w, f w = ∑ p ∈ J ×ˢ Finset.range M, c p * step σ w p

lemma onGrid_sum {κ : Type*} (A : Finset κ) {g : κ → Noise → ℝ}
    (h : ∀ k ∈ A, OnGrid σ J M (g k)) : OnGrid σ J M (fun w => ∑ k ∈ A, g k w) := by
  classical
  choose! c hc using h
  refine ⟨fun p => ∑ k ∈ A, c k p, fun w => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hk => hc k hk w

/-- An increment between two times of the grid. -/
lemma onGrid_step {i : ℤ} (hi : i ∈ J) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M) :
    OnGrid σ J M (fun w => w i (σ b) - w i (σ a)) := by
  classical
  refine ⟨fun p => if p.1 = i ∧ p.2 ∈ Finset.Ico a b then 1 else 0, fun w => ?_⟩
  rw [Finset.sum_product, Finset.sum_eq_single_of_mem i hi]
  · simp only [true_and, ite_mul, one_mul, zero_mul, step]
    rw [← Finset.sum_filter]
    have : Finset.filter (fun m => m ∈ Finset.Ico a b) (Finset.range M) = Finset.Ico a b := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [this, Finset.sum_Ico_sub (fun m => w i (σ m)) hab]
  · intro j _ hj
    exact Finset.sum_eq_zero fun m _ => by simp [hj]

/-- One monotone sequence visits any finite set of times. -/
lemma exists_grid (T : Finset Time) :
    ∃ (σ : ℕ → Time) (M : ℕ), Monotone σ ∧ ∀ t ∈ T, ∃ k ≤ M, σ k = t := by
  classical
  let e := T.orderEmbOfFin rfl
  refine ⟨fun k => if h : k < T.card then e ⟨k,h⟩ else T.sup id, T.card, ?_, ?_⟩
  · intro a b hab
    dsimp only
    by_cases hb : b < T.card
    · rw [dite_eq_left_of_eq_true (eq_true hb), dite_eq_left_of_eq_true (eq_true (hab.trans_lt hb))]
      exact e.monotone hab
    · rw [dite_eq_right_of_eq_false (eq_false hb)]
      split
      · exact Finset.le_sup (f := id) (T.orderEmbOfFin_mem rfl _)
      · exact le_rfl
  · intro t ht
    have : t ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact ht
    obtain ⟨k,rfl⟩ := this
    exact ⟨k,k.2.le,by simp⟩

/-- Finitely many sums of increments, each along its own partition, on one grid. -/
theorem common_grid {κ : Type*} (A : Finset κ) (g : κ → Noise → ℝ)
    (h : ∀ k ∈ A, ∃ (K : ℕ) (τ : ℕ → Time) (i : ℕ → ℤ), Monotone τ ∧
      ∀ w : Noise, g k w = ∑ m ∈ Finset.range K, (w (i m) (τ (m+1)) - w (i m) (τ m))) :
    ∃ (σ : ℕ → Time) (J : Finset ℤ) (M : ℕ), Monotone σ ∧ ∀ k ∈ A, OnGrid σ J M (g k) := by
  classical
  choose! K τ i hτ hg using h
  obtain ⟨σ,M,hσ,hv⟩ := exists_grid (A.biUnion fun k => (Finset.range (K k + 1)).image (τ k))
  refine ⟨σ,A.biUnion fun k => (Finset.range (K k)).image (i k),M,hσ,fun k hk => ?_⟩
  have e : g k = fun w => ∑ m ∈ Finset.range (K k),
      (w (i k m) (τ k (m+1)) - w (i k m) (τ k m)) := funext (hg k hk)
  rw [e]
  refine onGrid_sum _ fun m hm => ?_
  have hm := Finset.mem_range.mp hm
  have mem (j : ℕ) (hj : j ≤ K k) : ∃ q ≤ M, σ q = τ k j :=
    hv _ (Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩)
  obtain ⟨p,hp,ep⟩ := mem m hm.le
  obtain ⟨q,hq,eq⟩ := mem (m+1) hm
  have hi : i k m ∈ A.biUnion fun k => (Finset.range (K k)).image (i k) :=
    Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)⟩
  rcases le_total p q with hpq | hpq
  · rw [← ep, ← eq]
    exact onGrid_step hi hpq hq
  · have same : τ k (m+1) = τ k m :=
      le_antisymm (by rw [← ep, ← eq]; exact hσ hpq) (hτ k hk m.le_succ)
    exact ⟨0,fun w => by simp [same]⟩

end TetrominoDeposition.Mix.Frac
