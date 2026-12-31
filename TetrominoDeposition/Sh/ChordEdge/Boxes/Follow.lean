/-
Le Chen. P:sh-chord B1. The sum along a fast chain forces a large sum on a prescribed list.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Centres
public import TetrominoDeposition.Sh.ChordEdge.Boxes.Deviation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

variable {H γ ξ : ℝ} {x q : ℕ → ℤ}

/-- The moving boxes contain the output of each piece. Account for the cap
on the actual reward and for the pieces below the displacement threshold. -/
lemma follow_sum (hf : readyFilm f) (hr : 0 < r) (hM : 0 < M)
    (hσ : 0 < σ) (hH : 0 < H) (b : ℝ)
    (hx : Chain (frames f) (labels f) t k x q) {s : Fin k → ℤ}
    (hs : ∀ i < k, x (k-i) ∈ Icc (leftEnd r ρ i (listOf s i))
      (leftEnd r ρ i (listOf s i) + (⌊ρ*r⌋₊:ℤ))) :
    let W := capped t ⌊ρ*r⌋₊ v M r σ b H (leftEnd r ρ)
    (∑ j ∈ Finset.range k, gain v M r q j) ≤
      (∑ i ∈ Finset.range k, rowOf id t k W i (listOf s i) f) +
      (∑ j ∈ Finset.range k, max (gain v M r q j - H) 0) +
      (2*H/σ) * ∑ j ∈ Finset.range k, |disp r x j - 1| := by
  intro W
  rw [← Finset.sum_range_reflect (gain v M r q) k,
    ← Finset.sum_range_reflect (fun j => max (gain v M r q j - H) 0) k,
    ← Finset.sum_range_reflect (fun j => |disp r x j - 1|) k,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hy := hs i hi'
  rw [show k-i = k-1-i+1 by omega] at hy
  have hq := hx.2 (k-1-i) (by omega)
  rw [show cut t (k-1-i+1) = cut t (k-1-i) + t from Edge.cut_succ' t _] at hq
  simp only [rowOf,rev,ite_eq_left hi',id_eq]
  exact piece_cost (v:=v) (b:=b) hf hr hM hσ hH hy _ hq

lemma follow (hf : readyFilm f) (hr : 1 ≤ r) (hρ : 0 < ρ) (hw : 4 ≤ ρ*r)
    (hM : 0 < M) (hσ : 0 < σ) (hH : 0 < H) (hγ : 0 < γ) (hL : 0 < L)
    (hl : 24 * (C+3) ≤ ρ * γ * L) (hξ : 0 < ξ)
    (hslow : (2*H/σ) * (C+3) / L ≤ ξ/8) (b : ℝ)
    (hx : Chain (frames f) (labels f) t k x q) (ha : fast r v M L C (ξ/16) k x q)
    (he : (∑ j ∈ Finset.range k, max (gain v M r q j - H) 0) ≤ ξ/8*k) :
    let W := capped t ⌊ρ*r⌋₊ v M r σ b H (leftEnd r ρ)
    ∃ s ∈ signedBall k ⌊γ*k⌋₊,
      -(ξ*k)/2 ≤ ∑ i ∈ Finset.range k, rowOf id t k W i (listOf s i) f := by
  intro W
  obtain ⟨s,hs,hy⟩ := centres hr hρ hw hγ hL hl hx.1 ha.2
  refine ⟨s,hs,?_⟩
  have hm : (2*H/σ) * ∑ j ∈ Finset.range k, |disp r x j - 1| ≤ ξ/8 * k := by
    refine (mul_le_mul_of_nonneg_left ha.2 (by positivity : 0 ≤ 2*H/σ)).trans ?_
    rw [show 2*H/σ * ((C+3)*k / L) = (2*H/σ * (C+3) / L)*k by ring]
    exact mul_le_mul_of_nonneg_right hslow (Nat.cast_nonneg k)
  have hu := follow_sum (v:=v) hf (zero_lt_one.trans_le hr) hM hσ hH b hx hy
  dsimp only at hu
  unfold W
  linarith only [hu, he, hm, ha.1, mul_nonneg hξ.le (Nat.cast_nonneg (α:=ℝ) k)]

end TetrominoDeposition.Sh.ChordEdge.Boxes
