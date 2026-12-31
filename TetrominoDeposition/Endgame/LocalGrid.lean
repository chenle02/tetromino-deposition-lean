/-
Le Chen. A union over two sites and integer times up to twice the horizon. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalVisits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}

lemma grid_cost (hA : 1 ≤ A) (ht : Sized D A t) (hC : 0 < C)
    (hp : ∀ s : Time, s ≤ 2*(t:Time) → ∀ y : ℤ,
      (P.prod μ).real {w | ¬ Safe D A t s y z w} ≤ C)
    (hs : s ≤ 2*(t:Time)) (hz : 1 ≤ z) (hm : reachBand A D.v*z ≤ m)
    (k : Cut) :
    (P.prod μ).real (D.exits k s y (m * D.width t)) ≤ 7*t*C := by
  let R : ℤ := ⌊m*D.width t⌋₊
  let V (j : ℕ) := {w | ¬ Safe D A t j (y+R) z w} ∪ {w | ¬ Safe D A t j (y-R) z w}
  let I := Finset.range (2*t+1)
  have sub : D.exits k s y (m * D.width t) ⊆
      {w | ¬ Safe D A t s y z w} ∪ ⋃ j ∈ I, V j := by
    intro w hex
    by_contra he
    refine path_stays hA ht hs hz (Classical.byContradiction fun h => he (.inl h)) hm ?_ k hex
    intro j hj i hd
    by_contra hv
    apply he
    refine .inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩)
    rcases hd with rfl | rfl
    · exact .inl hv
    · exact .inr hv
  have step (j : ℕ) (hj : j ∈ I) : (P.prod μ).real (V j) ≤ C+C := by
    have hh : j ≤ 2*t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have h : (j:Time) ≤ 2*(t:Time) := by exact_mod_cast hh
    exact real_union_two (hp _ h _) (hp _ h _)
  refine (measureReal_mono sub).trans ((real_union_two (hp s hs y)
    ((measureReal_biUnion_finset_le I V).trans (Finset.sum_le_sum step))).trans ?_)
  simp only [I,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  nlinarith [ht.1.trans ht.2.1]

end TetrominoDeposition.Endgame
