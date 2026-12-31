/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6f, Chapter 20. Condition on the last block, using
Q0 restart. Apply Cell.independent_cover as in Cell.IntervalRecursion.interval_step.
-/
module

public import TetrominoDeposition.Sh.UprightRate.ReturnWeight
import TetrominoDeposition.Sh.AnchorProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell
open Shells CuttingPlanarity BarTest
open Anchor (pre post axis Span span_pre used step_info)
open Function
open scoped Classical

namespace Return

variable {I : ℝ → ℝ}

open Cell.Return (depthOf)

def charge (θ : ℝ) (i : ℤ) (x : ℝ) : ℝ :=
  if |(i : ℝ)| ≤ 2*x then Real.exp (θ * x) else 0

lemma charge_meas (θ : ℝ) (i : ℤ) : Measurable (charge θ i) :=
  Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    (by fun_prop) measurable_const

lemma charge_nn (θ : ℝ) (i : ℤ) (x : ℝ) : 0 ≤ charge θ i x := by
  unfold charge
  split <;> positivity

lemma charge_sum (h : Clocks P N) (m : ℕ) (θ : ℝ) :
    ∀ᵐ ω ∂P, ∀ s : Finset ℤ, ∑ i ∈ s, charge θ i (height N m ω) ≤ endWeight N θ m ω := by
  filter_upwards [height_nat h m] with ω hv s
  obtain ⟨z,hz,hd⟩ := hv
  let J := Finset.Icc (-((z/2:ℕ):ℤ)) ((z/2:ℕ):ℤ)
  have sub : s.filter (fun i : ℤ => |(i : ℝ)| ≤ 2 * height N m ω) ⊆ J := by
    intro i hi
    have h' := (Finset.mem_filter.mp hi).2
    rw [hz] at h'
    have g : 2*|i| ≤ (z:ℤ) := by
      have : 2*|(i:ℝ)| ≤ z := by linarith
      exact_mod_cast this
    exact Finset.mem_Icc.mpr (abs_le.mp (show |i| ≤ ((z/2:ℕ):ℤ) by omega))
  unfold charge endWeight
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (Nat.cast_le.mpr (Finset.card_le_card sub)).trans ?_
  have e : J.card = 2*(z/2)+1 := by simp only [J,Int.card_Icc]; omega
  rw [e]
  exact_mod_cast (show 2*(z/2)+1 ≤ 16 * depthOf N m ω + 3 by omega)

/-- Cut an optimal path at time s. -/
lemma winner_cut {n : Counts} {s t : Time} {i : ℤ} {p : History} (hn : good n) (hst : s ≤ t)
    (hp : path n (pre t) (pre 0) p) (hi : p.start = i) (hwin : pay p = free n t i) :
    let q := p.restrict (pre t) (pre s)
    path n (pre t) (pre s) q ∧ q.start = i ∧ q.finish = p.site (pre s) ∧
      pay q + free n s (p.site (pre s)) = free n t i := by
  let q := p.restrict (pre t) (pre s)
  let r := p.restrict (pre s) (pre 0)
  have h₁ := AnchorTest.pre_antitone hst
  have h₂ := AnchorTest.pre_antitone (bot_le : (0 : Time) ≤ s)
  have hq : path n (pre t) (pre s) q := restrict_across hp.1 (.inl rfl) (.inl rfl)
    ⟨hp.2.1.le,h₁,h₂.trans_eq hp.2.2.symm⟩
  have hr : path n (pre s) (pre 0) r := restrict_across hp.1 (.inl rfl) (.inl rfl)
    ⟨hp.2.1.trans_le h₁,h₂,hp.2.2.symm.le⟩
  have hstart : q.start = i := by
    change p.site (pre t) = i
    rw [← hp.2.1,site_initial hp.1,hi]
  have hend : q.finish = p.site (pre s) := site_piece hp.1.2.2.2.1 ⟨h₁,le_rfl⟩
  refine ⟨hq,hstart,hend,le_antisymm ?_ ?_⟩
  · rw [← hend,← hstart]
    exact pay_add_free_le hn hq
  · have he : q.join r = p := by
      simpa only [hp.2.1,hp.2.2] using join_split hp.1 (pre s)
    have hadd := (BarTest.Link.concatenate hq hr hend).2.2
    rw [he,hwin] at hadd
    have hle : pay r ≤ free n s (p.site (pre s)) := (free_max hn s _).2 ⟨r,hr,rfl,rfl⟩
    exact hadd.trans_le (add_le_add_right hle _)

/-- A winning path selects a summand. The number of possible sites
is controlled by the late score, itself bounded by the depth there. -/
lemma charge_cover {n : Counts} (hn : good n) {θ : ℝ} (hθ : 0 ≤ θ) (s t : Time) :
    ∃ i, Real.exp (θ * free n (s+t) 0) ≤
      charge θ i ((anchorField (3/4) n 0 (moveWindow s (initialWindow t))).2 .output 0) *
      Real.exp (θ * free n s i) := by
  have hs : s ≤ s+t := le_self_add
  obtain ⟨p,hp,hi,hw⟩ := (flat_max hn (s := 0) (t := s+t) bot_le 0).1
  obtain ⟨hq,hj,hf,he⟩ := winner_cut hn hs hp hi hw
  let q := p.restrict (pre (s+t)) (pre s)
  have hq' : pay q ≤ Sh.score (3/4) n full 0 ⟨(s,s+t),hs⟩ .output 0 :=
    (flat_max hn hs 0).2 ⟨q,hq,hj,rfl⟩
  obtain ⟨h₁,_,h₂⟩ := pay_range hn hs hq
  have hl : (0:ℝ) ≤ q.steps.length := Nat.cast_nonneg _
  have hd : |(q.finish:ℝ) - q.start| ≤ 2 * pay q := h₂.trans (by linarith)
  change q.start = _ at hj
  change q.finish = _ at hf
  change pay q + _ = _ at he
  rw [hj, Int.cast_zero, sub_zero] at hd
  refine ⟨q.finish,?_⟩
  simp only [anchorField,moveWindow,initialWindow,add_zero,charge,
    ite_eq_left (hd.trans (mul_le_mul_of_nonneg_left hq' zero_le_two))]
  rw [← Real.exp_add,hf,← he,mul_add]
  exact Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left hq' hθ) _)

lemma exp_step (h : Clocks P N) {θ : ℝ} (hθ : 0 ≤ θ)
    (m : ℕ) (s : Time) :
    ∫ ω, Real.exp (θ * free (N ω) (s+m) 0) ∂P ≤
      (∫ ω, endWeight N θ m ω ∂P) * ∫ ω, Real.exp (θ * free (N ω) s 0) ∂P := by
  obtain ⟨hi,hd⟩ := (Sh.anchorLayer.{u}.2.2.2.2.2.1 (3/4) ⟨by norm_num,by norm_num⟩ Ω P N h).1 s
  let X := fun ω => anchorField (3/4) (N ω)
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
    (height_int h hθ (s+m)) (fun _ => (Real.exp_pos _).le)
    (fun _ _ => charge_nn _ _ _) (fun _ _ => (Real.exp_pos _).le)
    (fun i => hd.comp (ml i)) ?_ (fun i => hi.symm.comp (ml i) (mr i))
    (endWeight_int h m hθ) (height_int h hθ s) (fun _ => (Real.exp_pos _).le)
    (fun _ _ => charge_nn _ _ _) (charge_sum h m θ) ?_
  · intro i
    exact (BK.same_site h s i).comp
      (show Measurable (fun x : ℝ => Real.exp (θ * x)) by fun_prop)
  · filter_upwards [(depth_and_good h).2] with ω hn
    exact charge_cover hn hθ s m

end Return

end TetrominoDeposition.Sh.Upright.Gain
