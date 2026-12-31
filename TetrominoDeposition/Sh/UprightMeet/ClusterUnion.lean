/-
Le Chen. I10i V.2. Charge the cost and diameter failures once, then sum over the pieces
and the two extremes. Book, Chapter 20. Adapts Shells.Selected.ClusterUnion.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.ClusterTransfer
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Variables (Scales)
open Selected.Cluster (piece_end)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : Scales} {s A T r h w W d u v z v₀ : ℝ} {n m N : ℕ}
  {site : Fin m → ℤ} {offer : Fin m → ℝ}

/-- Outer probabilities suffice. The path existence clause of MeetsOften
is supplied on a full event and does not cost a further error term. -/
lemma cluster_union (X : Ω → AxisZ)
    (hB : 0 ≤ S.B s) (hn : 0 < n) (hr : 0 < r)
    (hN : N*(n*r) = T) (hh : 4*(n*r) ≤ h) (hs : s ≤ n*r)
    (hd : A*S.B (n*r) ≤ d) (hw : w ≤ W)
    (hex : ∀ᵐ ω ∂μ, ∀ right, ∃ p, Chosen T site offer right (X ω) p)
    (hcost : μ.real {ω | ¬ ∀ p, Near (X ω) 0 T (Free site offer) (S.B s) p →
      PieceCost S v₀ s A p} ≤ u)
    (hwide : μ.real {ω | ¬ ¬ Priced.Wide 0 T (S.B s) w (.free site) offer (X ω)} ≤ v)
    (hmiss : ∀ a : ℝ, 0 ≤ a → a+n*r ≤ T → ∀ right,
      μ.real {ω | Miss v₀ T a r n W d site offer right (X ω)} ≤ z) :
    μ.real {ω | ¬ MeetsOften T h (S.B s) site offer (X ω)} ≤
      u + v + 2*N*z := by
  let E := fun j : ℕ => fun right =>
    {ω | Miss v₀ T (j*(n*r)) r n W d site offer right (X ω)}
  let A₀ := {ω | ¬ ∀ p, Near (X ω) 0 T (Free site offer) (S.B s) p → PieceCost S v₀ s A p}
  let A₁ := {ω | ¬ ¬ Priced.Wide 0 T (S.B s) w (.free site) offer (X ω)}
  let U := fun j => E j true ∪ E j false
  have hL := mul_pos (Nat.cast_pos.mpr hn) hr
  have hu : ∀ j ∈ Finset.range N, μ.real (U j) ≤ 2*z := by
    intro j hj
    have he := hmiss (j*(n*r)) (mul_nonneg (Nat.cast_nonneg _) hL.le)
      (piece_end hL hN (Finset.mem_range.mp hj))
    rw [two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add (he true) (he false))
  have hv : μ.real (⋃ j ∈ Finset.range N, U j) ≤ 2*N*z := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hu).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  refine le_trans (b := μ.real ((A₀ ∪ A₁) ∪ ⋃ j ∈ Finset.range N, U j)) ?_
    ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add hcost hwide)) hv))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hex] with ω hω hbad
  by_contra hn'
  have hh' := not_or.mp (show ¬ (ω ∈ A₀ ∪ A₁ ∨ ω ∈ ⋃ j ∈ Finset.range N, U j) from hn')
  have ha := not_or.mp hh'.1
  apply hbad
  refine cluster_meets hB hn hr hN hh hs hd hw hω (not_not.mp ha.1) (not_not.mp ha.2) ?_
  intro j hj right hm
  apply hh'.2
  refine mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,?_⟩
  cases right
  · exact Or.inr hm
  · exact Or.inl hm

end TetrominoDeposition.Sh.Upright.Trace.Meet
