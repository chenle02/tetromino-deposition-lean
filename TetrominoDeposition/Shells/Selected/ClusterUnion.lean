/-
Le Chen. Sum over both extreme winners and partition pieces, charging shared errors once.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.ClusterTransfer
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Cluster

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
  {s A T r h w W d u v z : ℝ} {n m N : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ}

lemma union (hB : 0 ≤ D.B s) (hn : 0 < n) (hr : 0 < r)
    (hN : N*(n*r) = T) (hh : 4*(n*r) ≤ h) (hs : s ≤ n*r)
    (hd : A*D.B (n*r) ≤ d) (hw : w ≤ W)
    (hcost : D.law.real {ω | ∃ p, Contender (slab 0 T (D.read ω)) (Free site offer)
      (D.B s) p ∧ ¬ RangeCost D.S D.v s A p} ≤ u)
    (hwide : D.law.real {ω | Wide 0 T (D.B s) w (.free site) offer (D.read ω)} ≤ v)
    (hmiss : ∀ a : ℝ, 0 ≤ a → a+n*r ≤ T → ∀ right,
      D.law.real {ω | Miss D.v T a r n W d site offer right (D.read ω)} ≤ z) :
    D.law.real {ω | ¬ MeetsOften T h (D.B s) site offer (D.read ω)} ≤
      u + v + 2*N*z := by
  let E := fun j : ℕ => fun right =>
    {ω | Miss D.v T (j*(n*r)) r n W d site offer right (D.read ω)}
  let A₀ := {ω | ∃ p, Contender (slab 0 T (D.read ω)) (Free site offer) (D.B s) p ∧
    ¬ RangeCost D.S D.v s A p}
  let A₁ := {ω | Wide 0 T (D.B s) w (.free site) offer (D.read ω)}
  let U := fun j => E j true ∪ E j false
  have hL := mul_pos (Nat.cast_pos.mpr hn) hr
  have hu : ∀ j ∈ Finset.range N, D.law.real (U j) ≤ 2*z := by
    intro j hj
    have he := hmiss (j*(n*r)) (mul_nonneg (Nat.cast_nonneg _) hL.le)
      (piece_end hL hN (Finset.mem_range.mp hj))
    rw [two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add (he true) (he false))
  have hv : D.law.real (⋃ j ∈ Finset.range N, U j) ≤ 2*N*z := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hu).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  refine le_trans (b := D.law.real ((A₀ ∪ A₁) ∪ ⋃ j ∈ Finset.range N, U j)) ?_
    ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add hcost hwide)) hv))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hbad
  by_contra hn'
  have hh' := not_or.mp (show ¬ (ω ∈ A₀ ∪ A₁ ∨ ω ∈ ⋃ j ∈ Finset.range N, U j) from hn')
  have ha := not_or.mp hh'.1
  apply hbad
  refine meets (D.cut _ hω.1) hB hn hr hN hh hs hd hw ha.1 ha.2 ?_
  intro j hj right hm
  apply hh'.2
  refine mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,?_⟩
  cases right
  · exact Or.inr hm
  · exact Or.inl hm

end Cluster

end TetrominoDeposition.Shells.Selected
