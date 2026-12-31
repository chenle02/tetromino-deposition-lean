/-
Le Chen. T:sh-order, I11a. P:sh-bar-count A1. Book, Chapter 20. Assembly on the given
measurable event.
-/
module

public import TetrominoDeposition.Sh.UprightOrdinaryProofEntry
public import TetrominoDeposition.Sh.UprightOrdinaryProofRestriction
public import TetrominoDeposition.Sh.UprightOrdinaryProofSupport
public import TetrominoDeposition.Shells.Variables.Exponents

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Ordinary

open Graphical Shells Shells.Variables

universe u

variable {S : Scales} {g : ℝ → ℝ}

lemma ordinary_slab (f : S.Physical g) (geom : Geometry)
    {n : Counts} {K C : ℝ} {p P : ℕ} {e : Time} {T z y : ℝ}
    (hn : good n) (hK : 1 ≤ K)
    (hc : Control S (g 0) K C p P (-((e : ℝ)+T)) T z y (Anchor.axis n)) :
    OrdinarySlab S (g 0) K C p P e T z y n := by
  intro D s hD hs L hsize a b hab q hs' _
  have hs0 := f.t₀_pos.trans_le hs
  have hw := f.W_pos (hs0.trans_le hs')
  have hb := f.pos s hs0
  have hw' : 0 ≤ K * S.W q := by positivity
  have hb' : 0 ≤ K * S.B s := by positivity
  have h := hc D s hD hs hsize a b hab.1.1 hab.1.2.1 hab.2.1
    (by linarith [hab.2.2]) hs'
  constructor
  · intro i hi
    obtain ⟨conn, parts⟩ := h i hi
    have fin := ((geom.2 n hn).2 a b hab.1).1 i
    constructor
    · exact entry_bounds fin conn parts hw' hb' hs' (by simp)
    · intro j hj
      apply entry_bounds fin conn parts hw' hb' hs'
      rintro x hx
      cases hx
      exact hj
  · intro k pairs A r hr hi hj
    exact (h r.start hi).2 r rfl (tested_of_contender hr hj)

theorem intervals (paths : UprightPaths.{u}) (h : Dual.Standing S g)
    (input : SlabCosts.{u} S g) : Upright.Intervals.{u} S (g 0) := by
  intro K hK
  obtain ⟨B₀, hB, pick⟩ := smaller h
  obtain ⟨J, hJ, hr⟩ := large_J h.physical B₀
  let ε := 1/(40*J)
  have hj : 0 < J := by linarith
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε < 1/4 := by
    unfold ε
    rw [div_lt_iff₀ (by positivity : 0 < 40*J)]
    linarith
  have hsmall : 20*J*ε ≤ 1 := by
    unfold ε
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 40*J)]
    linarith
  obtain ⟨q, l, C, k, hcone, hC, hk, slab⟩ := input ε ⟨hε,hε'⟩
  obtain ⟨F, hf, hq, hl⟩ := pick q l hcone
  obtain ⟨C', p, P, hCC', hp, hpP, ctrl⟩ :=
    controlled paths.join h.physical hf h.even hB hJ hr hε hsmall hK hC hk
  have hP : 1 ≤ P := by
    by_contra! hm
    have hzero : P = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_mul] at hpP
    exact (not_lt_of_ge p.cast_nonneg) hpP
  refine ⟨C', p, P, hC.trans hCC', hp, hP, hpP, ?_⟩
  intro e T z y hT hy
  obtain ⟨A, hm, hloc, herr, hok⟩ := slab e T z y (h.physical.t₀_ge.trans hT) hy
  refine ⟨A, hm, hloc, ?_, ?_⟩
  · intro Ω _ P _ N hN
    exact (herr Ω P N hN).trans (mul_le_mul_of_nonneg_right hCC' (Real.exp_pos _).le)
  · intro n hn hnA
    apply ordinary_slab h.physical paths.geometry hn hK
    exact ctrl _ _ _ _ _ hT hy (paths.geometry.2 n hn).1
      (estimate paths.geometry h hcone hf hq hl (by linarith) hn (hok n hn hnA))

end TetrominoDeposition.Sh.Upright.Ordinary

namespace TetrominoDeposition.Sh

/-- P:sh-bar-count, A1. Physical scales and even convex speed suffice
for the support estimates. The interval conclusion also uses I10a and
the III.3 comparison from I10e on the same clocks. -/
theorem uprightOrdinary.{u} : UprightOrdinary.{u} where
  support := Upright.Ordinary.support
  intervals := fun h S g hS => Upright.Ordinary.intervals h (S := S) (g := g) hS

end TetrominoDeposition.Sh
