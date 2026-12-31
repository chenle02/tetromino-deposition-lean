/-
Le Chen. Exclude even a tied winner that leaves and returns. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalVisit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*}
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}
  {w : Ω × Profile ℝ}

lemma visit_budget (hA : 1 ≤ A) (ht : Sized D A t) (hz : 1 ≤ z)
    (hw : Safe D A t s y z w)
    {k : ℕ} {i : ℤ} {u : Time} {l : ℤ} (hk : Safe D A t k i z w)
    (hu : u ≤ s) (hl : l ∈ weightsAt (D.N w.1) (marks (D.A w.1)) u s i y)
    (hc : D.gain s y w ≤ D.gain k i w + |D.v| +
      ((l:ℝ) - ((s:ℝ)-u)*D.v + (w.2 i - w.2 y))) :
    distance i y + 1 ≤ reachBand A D.v * z * D.width t := by
  have hb := ht.1
  have hf : 0 ≤ 4 * A * D.B t := by positivity
  have hp := gain_band hA ht hz hk
  have h₁ : 1 ≤ z * D.width t := one_le_mul_of_one_le_of_one_le hz (one_le_pow₀ hb)
  have h₂ : D.B t ≤ z * D.width t :=
    le_trans (show D.B t ≤ D.B t^2 by nlinarith) (le_mul_of_one_le_left (sq_nonneg _) hz)
  unfold reachBand
  linarith only [later_cost hA ht hz hw hu hl,gain_lower hA ht hz hw,hp,h₁,
    mul_le_mul_of_nonneg_left hc hf,mul_le_mul_of_nonneg_left (le_abs_self (D.gain k i w)) hf,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4*A*|D.v| by positivity)]

lemma path_stays (hA : 1 ≤ A) (ht : Sized D A t) (hs : s ≤ 2*(t:Time))
    (hz : 1 ≤ z) (hw : Safe D A t s y z w) (hm : reachBand A D.v*z ≤ m)
    (hf : ∀ k : ℕ, k ≤ 2*t → ∀ i : ℤ, (i = y + (⌊m*D.width t⌋₊:ℕ) ∨
      i = y - (⌊m*D.width t⌋₊:ℕ)) → Safe D A t k i z w) (c : Cut) :
    w ∉ D.exits c s y (m*D.width t) := by
  rintro ⟨⟨cs,i,j⟩,hp,he,ho⟩
  have hr := (show 0 ≤ reachBand A D.v*z from
    zero_le_one.trans (one_le_mul_of_one_le_of_one_le (reachBand_one hA _) hz)).trans hm
  have hp' : 0 ≤ D.width t := sq_nonneg _
  obtain ⟨a,d,he',hd⟩ := exit_prefix hp (mul_nonneg hr hp') ho
  obtain ⟨u,l,f,hu,hl,hf',hj⟩ := prefix_time hp a d he'
  obtain ⟨k,hk,hc⟩ := visit_charge hw.1 hs hu hf' he hj
  have hv := visit_budget hA ht hz hw (hf k hk _ hd) hu ⟨a,hl⟩ hc
  have hd' : distance (y + a.sum) y = (⌊m*D.width t⌋₊:ℝ) := by
    rcases hd with hl | hl <;> rw [hl] <;> simp [distance]
  rw [hd'] at hv
  exact (Nat.lt_floor_add_one (m*D.width t)).not_ge (hv.trans (mul_le_mul_of_nonneg_right hm hp'))

end TetrominoDeposition.Endgame
