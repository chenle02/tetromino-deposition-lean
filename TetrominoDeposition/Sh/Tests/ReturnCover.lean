/-
Le Chen. Chapter 20. Condition on the last block, using Q0 restart. Apply
Cell.independent_cover as in Cell.IntervalRecursion.interval_step.
-/
module

public import TetrominoDeposition.Sh.Tests.ReturnWeight

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Shells Anchor CuttingPlanarity
open Function
open scoped Classical

namespace SquareReturn

variable {I : ℝ → ℝ}

open Cell.Return (depthOf)

def charge (θ : ℝ) (i : ℤ) (x : ℝ) : ℝ :=
  if |(i : ℝ)| ≤ x then Real.exp (θ * x) else 0

lemma charge_meas (θ : ℝ) (i : ℤ) : Measurable (charge θ i) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    (by fun_prop) measurable_const

lemma charge_nn (θ : ℝ) (i : ℤ) (x : ℝ) : 0 ≤ charge θ i x := by
  unfold charge
  split <;> positivity

lemma charge_sum (h : Clocks P N) (m : ℕ) (θ : ℝ) :
    ∀ᵐ ω ∂P, ∀ s : Finset ℤ, ∑ i ∈ s, charge θ i (height N m ω) ≤ endWeight N θ m ω := by
  filter_upwards [height_nat h m] with ω hv s
  obtain ⟨z,hz,hd⟩ := hv
  let J := Finset.Icc (-(z:ℤ)) (z:ℤ)
  have sub : s.filter (fun i : ℤ => |(i : ℝ)| ≤ height N m ω) ⊆ J := by
    intro i hi
    have h' := (Finset.mem_filter.mp hi).2
    rw [hz] at h'
    exact Finset.mem_Icc.mpr (abs_le.mp (show |i| ≤ (z:ℤ) by exact_mod_cast h'))
  unfold charge endWeight
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (Nat.cast_le.mpr (Finset.card_le_card sub)).trans ?_
  have e : J.card = 2*z+1 := by simp only [J,Int.card_Icc]; omega
  rw [e]
  push_cast
  linarith only [show (z : ℝ) ≤ 4 * depthOf N m ω by exact_mod_cast hd]

/-- A winning path selects a summand. The number of possible sites
is controlled by the late score, itself bounded by the depth there. -/
lemma charge_cover {n : Counts} (hn : good n) {θ : ℝ} (hθ : 0 ≤ θ) (s t : Time) :
    ∃ i, Real.exp (θ * free n (s+t) 0) ≤
      charge θ i ((anchorField 1 n 0 (moveWindow s (initialWindow t))).2 .output 0) *
      Real.exp (θ * free n s i) := by
  have hs : s ≤ s+t := le_self_add
  obtain ⟨p,hp,hi,hw⟩ := (flat_max pathAgreement pathMaxima scoreMaxima hn
    (s := 0) (t := s+t) bot_le 0).1
  obtain ⟨hq,hj,hf,he⟩ := winner_cut pathAgreement pathMaxima scoreMaxima hn hs hp hi hw.symm
  let q := p.restrict (pre (s+t)) (pre s)
  have hq' : Anchor.pay q ≤ Sh.score 1 n full 0 ⟨(s,s+t),hs⟩ .output 0 :=
    (flat_max pathAgreement pathMaxima scoreMaxima hn hs 0).2 ⟨q,hq,hj,rfl⟩
  have hd := distance_le_pay pathAgreement wordLaw hn hs hq
  change |(q.finish:ℝ) - q.start| ≤ Anchor.pay q at hd
  change q.start = _ at hj
  change q.finish = _ at hf
  change Anchor.pay q + _ = _ at he
  rw [hj, Int.cast_zero, sub_zero] at hd
  refine ⟨q.finish,?_⟩
  simp only [anchorField,moveWindow,initialWindow,add_zero,charge,ite_eq_left (hd.trans hq')]
  rw [← Real.exp_add,hf,← he,mul_add]
  exact Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left hq' hθ) _)

lemma exp_step (hl : AnchorLayer.{u}) (h : Clocks P N) {θ : ℝ} (hθ : 0 ≤ θ)
    (m : ℕ) (s : Time) :
    ∫ ω, Real.exp (θ * free (N ω) (s+m) 0) ∂P ≤
      (∫ ω, endWeight N θ m ω ∂P) * ∫ ω, Real.exp (θ * free (N ω) s 0) ∂P := by
  obtain ⟨hi,hd⟩ := (hl.2.2.2.2.2.1 1 ⟨zero_lt_one,le_rfl⟩ Ω P N h).1 s
  let X := fun ω => anchorField 1 (N ω)
  let U := fun i ω => charge θ i ((X ω 0 (moveWindow s (initialWindow m))).2 .output 0)
  let G := fun i ω => charge θ i (height N m ω)
  let V := fun i ω => Real.exp (θ * free (N ω) s i)
  let L := fun i (x : Counts × AnchorField) =>
    charge θ i ((x.2 0 (initialWindow m)).2 .output 0)
  have ml (i) : Measurable (L i) := (charge_meas _ _).comp (by fun_prop)
  let R := fun i (x : Counts × (ℤ → {w : Cell.Window // w.val.2 ≤ s} →
      (ℤ → ℝ) × (EndFixed → ℝ → ℝ))) =>
        Real.exp (θ * (x.2 i ⟨initialWindow s,le_rfl⟩).2 .output 0)
  have mr (i) : Measurable (R i) := by fun_prop
  refine independent_cover (U := U) (V := V) (G := G)
    (height_int hl h hθ (s+m)) (fun _ => (Real.exp_pos _).le)
    (fun _ _ => charge_nn _ _ _) (fun _ _ => (Real.exp_pos _).le)
    (fun i => hd.comp (ml i)) ?_ (fun i => hi.symm.comp (ml i) (mr i))
    (endWeight_int hl h m hθ) (height_int hl h hθ s) (fun _ => (Real.exp_pos _).le)
    (fun _ _ => charge_nn _ _ _) (charge_sum h m θ) ?_
  · intro i
    exact (SquareBK.same_site hl.2.2.2.2.1 h s i).comp
      (show Measurable (fun x : ℝ => Real.exp (θ * x)) by fun_prop)
  · filter_upwards [(depth_and_good h).2] with ω hn
    exact charge_cover hn hθ s m

end SquareReturn

end TetrominoDeposition.Sh.AnchorTest
