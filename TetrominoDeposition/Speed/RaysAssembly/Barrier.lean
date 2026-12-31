/-
Le Chen. The list entropy is sublinear in the number of slabs. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Endpoints
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace TetrominoDeposition.Speed

namespace ListBarrier

lemma budget {A C b : ℝ} (hA : 0 < A) (hC : 0 < C) (hb : 0 < b) (lam : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      let x := (k : ℝ)
      let V := C * x^((3:ℝ)/4)
      Real.exp (A * (1+V) * Real.log (2+x+V)) * Real.exp (lam * V - b*x) < 1/4 := by
  let M := A * (1 + C)
  let N := M * Real.log (3+C) + lam * C + Real.log 4
  have ht := tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)
  have hz : Tendsto (fun x : ℝ => (M * Real.log x + N) / x^((1:ℝ)/4)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).tendsto_div_nhds_zero
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      (h.const_mul M).add ((tendsto_const_nhds (x := N)).div_atTop ht)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    hn.eventually (hz.eventually_lt_const hb)] with k hk hsmall
  let x := (k : ℝ)
  let w := x^((3:ℝ)/4)
  change 1 ≤ x at hk
  have hx : 0 < x := one_pos.trans_le hk
  have hw : 1 ≤ w := Real.one_le_rpow hk (by norm_num)
  have hwx : w ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hk (show (3:ℝ)/4 ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one x)
  have hprod : w * x^((1:ℝ)/4) = x := by
    rw [show w = x^((3:ℝ)/4) from rfl, ← Real.rpow_add hx]
    norm_num
  have hs : w * (M * Real.log x + N) < b * x := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left
      ((div_lt_iff₀ (Real.rpow_pos_of_pos hx ((1:ℝ)/4))).mp hsmall) (one_pos.trans_le hw))
    change w * (b * x^((1:ℝ)/4)) = b*x
    rw [mul_left_comm, hprod]
  have hlog : Real.log (2+x+C*w) ≤ Real.log (3+C) + Real.log x := by
    rw [← Real.log_mul (by positivity) hx.ne']
    exact Real.log_le_log (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hwx hC.le])
  have hpos : 0 ≤ Real.log (2+x+C*w) := Real.log_nonneg (by nlinarith)
  have hc : A * (1+C*w) * Real.log (2+x+C*w) ≤
      M*w * (Real.log (3+C) + Real.log x) := by
    apply mul_le_mul _ hlog hpos (by unfold M; positivity)
    unfold M
    nlinarith [mul_le_mul_of_nonneg_left hw hA.le]
  have hg : Real.log 4 ≤ w * Real.log 4 := le_mul_of_one_le_left
    (Real.log_nonneg (by norm_num)) hw
  change Real.exp (A * (1+C*w) * Real.log (2+x+C*w)) * Real.exp (lam*(C*w)-b*x) < 1/4
  have fourth : (1:ℝ)/4 = Real.exp (-Real.log 4) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 4), one_div]
  rw [← Real.exp_add, fourth, Real.exp_lt_exp]
  unfold N at hs
  linarith

end ListBarrier

/-- Only the two A5 predicates enter this comparison. -/
theorem listBarrier_of.{v} (lists : ListCount) (drift : NegativeDriftSum.{v}) :
    ListBarrier.{v} := by
  classical
  intro ρ C c lam₀ K hρ hC hc hlam₀
  obtain ⟨A,hA,_,count⟩ := lists ρ hρ
  obtain ⟨lam,b,_,hb,tail⟩ := drift c lam₀ K hc hlam₀
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (ListBarrier.budget hA hC hb lam)
  refine ⟨max 1 k₀,le_max_left _ _,?_⟩
  intro k hk Ω _ P _ B hm hi hmom hmean V
  have hv : 0 ≤ V := mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let S : Set (Fin k → ℤ) := {l | ∃ z : ℕ → ℝ, z 0 = 0 ∧
    (∑ i ∈ range (k-1), |z (i+1) - z i|) ≤ V ∧ ∀ i : Fin k, l i = follow ρ z i}
  have hs : S.Finite := (count k V hv).1
  let E := fun l : Fin k → ℤ => {ω | -V ≤ ∑ i, B i (l i) ω}
  have hprob : ∀ l, P.real (E l) ≤ Real.exp (lam*V - b*k) := by
    intro l
    exact tail Ω P k (fun i => B i (l i)) (fun i => hm i (l i)) (hi l)
      (fun i => hmom i (l i)) (fun i => hmean i (l i)) V hv
  have hcard : (hs.toFinset.card : ℝ) ≤ Real.exp (A*(1+V)*Real.log (2+k+V)) := by
    rw [← Set.ncard_eq_toFinset_card S hs]
    exact (count k V hv).2
  refine lt_of_le_of_lt (measureReal_mono (μ := P) (s₂ := ⋃ l ∈ hs.toFinset, E l) ?_ (measure_ne_top P _)) ?_
  · rintro ω ⟨z,hz,hvar,hscore⟩
    exact Set.mem_iUnion₂.mpr ⟨fun i => follow ρ z i,
      hs.mem_toFinset.mpr ⟨z,hz,hvar,fun _ => rfl⟩, hscore⟩
  · refine lt_of_le_of_lt (measureReal_biUnion_finset_le hs.toFinset E) ?_
    have hu := Finset.sum_le_card_nsmul hs.toFinset (fun l => P.real (E l))
      (Real.exp (lam*V - b*k)) (fun l _ => hprob l)
    rw [nsmul_eq_mul] at hu
    exact (hu.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)).trans_lt
      (hk₀ k ((le_max_right _ _).trans hk))

end TetrominoDeposition.Speed
