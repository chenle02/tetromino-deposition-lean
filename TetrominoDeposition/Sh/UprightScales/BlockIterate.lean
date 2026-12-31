/-
Le Chen. T:sh-order, I4a, following SQ1 Q4d. Successive blocks for the upright bar, using
the scalar sums of Ages.ChainSeries. Book, Chapter 20. Adapted from
Sh/Scales/BlockIterate.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.BlockPassage

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Mult

open Graphical
open Cell hiding later

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B l C c z V D h : ℝ} {F : Finset ℤ}

/-- Unit exponential bound on a single block, with its spatial penalty. -/
def Block (P : Measure Ω) (N : Ω → Counts) (r : Time) (V B l : ℝ) : Prop :=
  ∀ z : ℝ, ∀ F : Finset ℤ, narrow F (B/l) →
    P.real (field N ⁻¹' excess r (z*B + r*V) l F) ≤ Real.exp 6 * Real.exp (-z)

def bin (r : Time) (V B l : ℝ) (F : Finset ℤ) (k : ℕ) : Set AnchorField :=
  {X | k = 0 ∨ X ∈ excess r (k*B + r*V) l F}

lemma bin_m (r : Time) (V B l : ℝ) (F : Finset ℤ) (k : ℕ) :
    MeasurableSet (bin r V B l F k) := by
  by_cases hk : k = 0
  · simp [bin,hk]
  simpa only [bin,hk,false_or,ofPred_mem_eq] using excess_m r (k*B + r*V) l F

lemma bin_prob (H : Block P N r V B l) (hF : narrow F (B/l)) (k : ℕ) :
    P.real (field N ⁻¹' bin r V B l F k) ≤ Real.exp 6 * Real.exp (-(k:ℝ)) := by
  by_cases hk : k = 0
  · subst k
    refine measureReal_le_one.trans ?_
    simp [Real.one_le_exp_iff]
  exact (measureReal_mono fun _ h => Or.resolve_left h hk).trans (H k F hF)

lemma independent (I : AnchorLayer.{u}) (H : Clocks P N) (s : Time) (b : ℝ) (F : Finset ℤ)
    {E : Set AnchorField} (hE : MeasurableSet E) :
    P.real ((field N ⁻¹' high s b F) ∩ (fun ω => later s (field N ω)) ⁻¹' E) =
      P.real (field N ⁻¹' high s b F) * P.real (field N ⁻¹' E) := by
  let A : Set (Past s) := {X | ∃ i ∈ F, b < (X i ⟨initialWindow s,le_rfl⟩).2 .output 0}
  have ha : MeasurableSet A := by
    simp only [A,ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun i => MeasurableSet.inter (by by_cases h : i ∈ F <;> simp [h])
      (measurableSet_lt measurable_const (by fun_prop))
  rw [← eq_law ((fields I H).2.2.1 s) hE]
  exact (congrArg ENNReal.toReal (((fields I H).2.2.2 s).measure_inter_preimage_eq_mul
    A E ha hE)).trans ENNReal.toReal_mul

lemma split_high {n : Counts} (hn : good n) (hl : 0 < l) (hB : 0 < B)
    (hF : narrow F (B/l))
    (he : anchorField (3/4) n ∈ high (s+r) (z*B + ((s+r : Time) : ℝ)*V) F) :
    ∃ (k : ℕ) (j : ℤ), anchorField (3/4) n ∈
      high s ((z-(k:ℝ)-2+|(j:ℝ)|/4)*B + s*V) (shiftBox F (B/l) 0 j) ∧
      later s (anchorField (3/4) n) ∈ bin r V B l F k := by
  obtain ⟨y,hy,hz⟩ := he
  obtain ⟨x,q,hq,he⟩ := flat_cut hn s r y
  obtain ⟨j,hx⟩ := shiftBox_cover F (div_pos hB hl) 0 x
  obtain ⟨k,hk,hb⟩ := chain_reward_bin hB (q - r*V + l/2*|(x:ℝ)-y|)
  refine ⟨k,j,⟨x,hx,?_⟩,hk.imp_right fun h => (excess_iff hn _ _ _ _ _).mpr
    ⟨y,hy,x,q,hq,by linarith only [h]⟩⟩
  have hp := mul_le_mul_of_nonneg_right (shiftBox_penalty hF hx hy) hl.le
  rw [mul_assoc,div_mul_cancel₀ _ hl.ne',sub_zero] at hp
  rw [NNReal.coe_add] at hz
  linarith only [hz,hp,hb,he,hB, mul_nonneg hl.le (abs_nonneg ((x:ℝ)-y))]

lemma flat_zero {n : Counts} (hn : good n) (y : ℤ) :
    flat 0 y (anchorField (3/4) n) = 0 := by
  rw [flat_run hn]
  obtain ⟨x,a,hq,he⟩ := (run_best (3/4) full hn (le_refl (0 : Time)) 0 y).2
  rw [best_instant hn] at hq
  split at hq
  · rw [← WithBot.coe_zero,WithBot.coe_inj] at hq
    simp [he,← hq]
  · simp at hq

/-- Iterating the block bound costs one universal factor per step.
The proof uses the reward bins and signed spatial sum from Ages.ChainTail. -/
lemma iterate_block (I : AnchorLayer.{u}) (H : Clocks P N)
    (ht : Block P N r V B l) (hl : 0 < l) (hB : 0 < B) (k : ℕ) :
    ∀ z : ℝ, ∀ F : Finset ℤ, narrow F (B/l) →
    P.real (field N ⁻¹' high (k*r) (z*B + (k:ℝ)*r*V) F) ≤
      chainCost^k * Real.exp (-z/2) := by
  induction k with
  | zero =>
    intro z F _
    simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul]
    rcases le_or_gt z 0 with hz|hz
    · exact measureReal_le_one.trans (Real.one_le_exp_iff.mpr (by linarith only [hz]))
    have he : P.real (∅ : Set Ω) ≤ Real.exp (-z/2) := by simp [(Real.exp_pos _).le]
    refine le_trans (mono_ae ?_) he
    filter_upwards [(fields I H).1] with ω hn h
    obtain ⟨y,_,hy⟩ := h
    exact (hy.not_ge ((flat_zero hn y).le.trans (mul_pos hz hB).le)).elim
  | succ k ih =>
    intro z F hF
    let a := (k:Time)*r
    let S (n : ℕ) (j : ℤ) := (field N ⁻¹'
      high a ((z-n-2+|(j:ℝ)|/4)*B + a*V) (shiftBox F (B/l) 0 j)) ∩
      (fun ω => later a (field N ω)) ⁻¹' bin r V B l F n
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,pow_succ]
    refine chain_series (S := S) (pow_nonneg chainCost_pos.le k) ?_ ?_
    · filter_upwards [(fields I H).1] with ω hn hω
      apply split_high (s := a) (r := r) hn hl hB hF
      simpa only [Set.mem_preimage,field,a,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast] using hω
    intro n j
    unfold S
    rw [independent I H _ _ _ (bin_m _ _ _ _ _ _)]
    simp only [a,NNReal.coe_mul,NNReal.coe_natCast]
    exact mul_le_mul (ih _ _ (shiftBox_diameter _ _ _ _))
      (bin_prob ht hF n) measureReal_nonneg
      (mul_nonneg (pow_nonneg chainCost_pos.le _) (Real.exp_pos _).le)

end TetrominoDeposition.Sh.UprightScales.Mult
