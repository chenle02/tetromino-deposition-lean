/-
Le Chen. P:sh-chord B1. The test at a signed tilt follows from the L¹ velocity limit. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Travel
public import TetrominoDeposition.Cell.SpeedLimit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time}

/-- The testing slope and the duration of one piece are fixed as k increases. -/
lemma long_test (h : Inputs μ P N B) (u : ℝ) (ht : 0 < t) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, AtLeast P (1-η) fun ω =>
      good (N ω) ∧ exactDepth (N ω) ∧
      (cut t k : ℝ) * velocity P N B u - ε * k ≤ scoreFromZero N B .output u 0 (cut t k) ω := by
  let v := velocity P N B u
  let Z (k : ℕ) (ω : Ω) := |scoreFromZero N B .output u 0 (cut t k) ω / (cut t k : ℝ) - v|
  have ht' : 0 < (t : ℝ) := ht
  have hp : 0 < ε / t := div_pos hε ht'
  have hl : Tendsto (fun k : ℕ => ∫ ω, Z k ω ∂P) atTop (𝓝 0) :=
    (mean_limit h .output u 0).comp (Edge.cut_tendsto ht)
  filter_upwards [hl.eventually (gt_mem_nhds (mul_pos hp hη)),eventually_ge_atTop 1] with k hk hk1
  have hi : Integrable (Z k) P :=
    ((ratio_integrable h .output u 0 (cut t k)).sub (integrable_const v)).abs
  have hb := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ => abs_nonneg _) hi (ε / t)
  refine AtLeast.of_outer (S := {ω | ε / t ≤ Z k ω}) ?_ ?_
  · rw [sub_sub_cancel]
    exact le_of_mul_le_mul_left (hb.trans hk.le) hp
  · filter_upwards [search_event h.1] with ω hω
    intro he
    refine ⟨hω.1,hω.2,?_⟩
    have hk' : (0:ℝ) < k := by exact_mod_cast hk1
    have heq : (cut t k : ℝ) = k * t := by simp [cut]
    have hk0 : (0:ℝ) < cut t k := by rw [heq]; positivity
    have hu := (abs_lt.mp (lt_of_not_ge (show ¬ ε / t ≤ Z k ω from he))).1
    have hd := (lt_div_iff₀ hk0).mp (lt_sub_iff_add_lt.mp hu)
    have hid : (-(ε / t) + v) * (cut t k : ℝ) = (cut t k : ℝ) * v - ε * k := by
      rw [heq]; field_simp; ring
    exact hid.ge.trans hd.le

/-- A maximizing path gives ordinary integer rewards on all physical pieces. -/
lemma split_test {n : Counts} {m : Marks} (hn : good n) (hd : exactDepth n)
    (hr : 0 < r) (hM : 0 < M)
    (h : k * r * (v + p * (L * M / r)) - ε * M * k ≤
      lineScore n m 0 (initialWindow (cut t k)) .output (L * M / r)) :
    ∃ x q, Chain n m t k x q ∧ -ε * k ≤
      ∑ j ∈ Finset.range k, (gain v M r q j + L * (disp r x j - p)) := by
  let u := L * M / r
  obtain ⟨x,Q,hk,hc,he⟩ := Edge.best_chain (b := m) hn hd t k u
  obtain ⟨q,hq,hQ⟩ := Edge.chain_split k Q hc
  refine ⟨x,q,⟨hk,fun j hj =>
    ((passage_coe hn (Edge.cut_mono t (Nat.le_succ j))).mp (hq j hj)).1⟩,?_⟩
  have hqR : ∑ j ∈ Finset.range k, (q j : ℝ) = Q := by exact_mod_cast hQ
  have hsum : (∑ j ∈ Finset.range k, (gain v M r q j + L * (disp r x j - p))) =
      (Q + u * x 0 - k * r * (v + p * u)) / M := by
    simp only [gain,disp,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,
      Finset.sum_sub_distrib,hqR,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      Finset.sum_range_sub' (fun j => (x j : ℝ)) k,hk,Int.cast_zero,sub_zero,u]
    field_simp
    ring
  rw [hsum,le_div_iff₀ hM,he]
  change k * r * (v + p * u) - ε * M * k ≤
    lineScore n m 0 (initialWindow (Edge.cut t k)) .output u at h
  linarith

theorem tilt_test (hμ : 0 < chordClock μ) (h : Inputs μ P N B) :
    TiltTest μ P N B (chordSpeed μ P N B) := by
  intro p hp r T L hr _ ε η hε hη
  have hr' : 0 < r := by linarith
  let t := chordTime μ r
  let g := chordSpeed μ P N B
  let M := scale μ P N B (g 0) T r
  let u := L * M / r
  have hM : 0 < M := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (Real.one_le_rpow hr (by norm_num)))
  have ht : 0 < t := Real.toNNReal_pos.mpr (div_pos hr' hμ)
  filter_upwards [long_test h u ht (mul_pos hε hM) hη] with k hk
  refine hk.weaken le_rfl ?_
  rintro ω ⟨hn,hd,hs⟩
  refine split_test hn hd hr' hM (le_trans ?_ hs)
  refine sub_le_sub ?_ le_rfl
  have he : (cut t k : ℝ) * velocity P N B u = k * r * g u := by
    simp only [cut,NNReal.coe_mul,NNReal.coe_natCast,t,duration hμ hr'.le,g,chordSpeed]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (hp u) (by positivity)

end TetrominoDeposition.Sh.ChordEdge.Boxes
