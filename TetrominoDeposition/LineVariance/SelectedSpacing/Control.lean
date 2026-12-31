/-
Le Chen. T:line-variance, L:jar-spacing. One event at M = 2, Chapter 13. The budget and
union bounds adapt Cell/GridLog and GridFailure to silent blocks of twenty consecutive
anchors.
-/
module

public import TetrominoDeposition.LineVariance.SelectedSpacing.Record
public import TetrominoDeposition.LineVariance.SelectedSpacing.Barriers
public import TetrominoDeposition.Cell.GridLog

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.LineVariance.SelectedSpacing

open Graphical

open Cell.Competition (slice_log slice_width)
open Cell (real_event_le)

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {i k : ℕ}

def scale : ℝ := 4 / Real.exp (-20)

def budget (x : ℝ) := ⌈scale * Real.log (2+x)⌉₊

lemma budget_spec {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ budget x ∧ (budget x : ℝ) ≤ (scale + 1) * Real.log (2+x) ∧
    Real.exp (-Real.exp (-20) * budget x) ≤ 1 / x^4 := by
  have hp : 0 < x := by linarith
  have hl := slice_log hx
  have hq : 0 < scale * Real.log (2+x) :=
    mul_pos (by unfold scale; positivity) (by linarith)
  refine ⟨Nat.ceil_pos.mpr hq,?_,?_⟩
  · have hc := Nat.ceil_lt_add_one hq.le
    unfold budget
    linarith
  · have he := Nat.le_ceil (scale * Real.log (2+x))
    have hg : 4 * Real.log x ≤ Real.exp (-20) * budget x := by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hp (by linarith :
        x ≤ 2+x)) (by norm_num : (0:ℝ) ≤ 4)) ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
      rw [scale,← mul_assoc,mul_div_cancel₀ _ (Real.exp_pos _).ne']
    rw [neg_mul,Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    simpa only [Real.exp_natCast_mul,Real.exp_log hp] using Real.exp_le_exp.mpr
      (show (4:ℕ) * Real.log x ≤ Real.exp (-20) * budget x by push_cast; exact hg)

def tooLong (N : Ω → Counts) (T : Time) (r k i : ℕ) :=
  ⋃ a ∈ Finset.Icc (-(r:ℤ)) (r:ℤ), {ω | ¬ small (N ω) T i a (20*(10*k))}

lemma long_bound (h : Clocks P N) (hT : 2 ≤ T) (hk : 1 ≤ k)
    (r i : ℕ) (hi : i < ⌈(T:ℝ)⌉₊) :
    P.real (tooLong N T r k i) ≤ (2*r+1:ℝ) * (3 * Real.exp (-Real.exp (-20) * k)) := by
  have eq : (Finset.Icc (-(r:ℤ)) (r:ℤ)).card = 2*r+1 := by rw [Int.card_Icc]; omega
  unfold tooLong
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun j _ => small_tail h hT hi hk j)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,eq]
  push_cast
  exact le_rfl

def radius (T : Time) : ℕ := ⌈402*(T:ℝ)+8⌉₊

def largeLists (N : Ω → Counts) (T : Time) :=
  ⋃ i ∈ Finset.range ⌈(T:ℝ)⌉₊, tooLong N T (radius T) (budget T) i

lemma large_bound (h : Clocks P N) (hT : 2 ≤ T) :
    P.real (largeLists N T) ≤ 4890 / (T:ℝ)^2 := by
  have ht : 2 ≤ (T:ℝ) := by exact_mod_cast hT
  have hp : 0 < (T:ℝ) := by linarith
  obtain ⟨hk,_,hb⟩ := budget_spec ht
  have hn : (⌈(T:ℝ)⌉₊:ℝ) ≤ 2*T := by linarith [Nat.ceil_lt_add_one (show 0 ≤ (T:ℝ) from T.2)]
  have hr : 2*(radius T:ℝ)+1 ≤ 815*T := by
    unfold radius
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 402*(T:ℝ)+8 by positivity)]
  unfold largeLists
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi =>
    long_bound h hT hk _ i (Finset.mem_range.mp hi)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  calc
    _ ≤ 2*(T:ℝ) * (815*T * (3*(1/(T:ℝ)^4))) := by gcongr
    _ = _ := by field_simp; ring

/-- A single term of the exponential series bounds the probability
of the forbidden chain. No choice of a maximizing path enters. -/
lemma chain_tail (h : Clocks P N) (T : Time) (y : ℤ) :
    P.real {ω | chain (N ω) 0 (⌊100 * (T:ℝ)⌋₊ + 1) y (Ioc 0 T)} ≤ Real.exp (-(T:ℝ)) := by
  let l := ⌊100 * (T:ℝ)⌋₊ + 1
  have hd := ((depth_and_good h).1 0 T bot_le y l (Nat.succ_pos _)).2
  rw [NNReal.coe_zero,sub_zero] at hd
  refine hd.trans ?_
  have he := Real.pow_div_factorial_le_exp _
    (mul_nonneg (Real.exp_pos 1).le (show 0 ≤ 24*(T:ℝ) by positivity)) l
  rw [mul_pow,← Real.exp_natCast_mul,mul_one,mul_div_assoc] at he
  apply le_of_mul_le_mul_left _ (Real.exp_pos (l:ℝ))
  refine he.trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hl : 100*(T:ℝ) < (l:ℝ) := by
    unfold l
    push_cast
    exact Nat.lt_floor_add_one _
  linarith [T.coe_nonneg,mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le T.coe_nonneg]

def deep (N : Ω → Counts) (T : Time) :=
  ⋃ y ∈ Finset.Icc (0 : ℤ) (⌊(T:ℝ)⌋₊:ℤ),
    {ω | chain (N ω) 0 (⌊100 * (T:ℝ)⌋₊ + 1) y (Ioc 0 T)}

lemma deep_bound (h : Clocks P N) (hT : 2 ≤ T) :
    P.real (deep N T) ≤ 12 / (T:ℝ)^2 := by
  have ht : 2 ≤ (T:ℝ) := by exact_mod_cast hT
  have hp : 0 < (T:ℝ) := by linarith
  have he : Real.exp (-(T:ℝ)) ≤ 6 / (T:ℝ)^3 := by
    rw [Real.exp_neg,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (Real.exp_pos _)]
    have ha := Real.pow_div_factorial_le_exp _ T.2 3
    norm_num [Nat.factorial] at ha
    linarith
  have hc : (Finset.Icc (0:ℤ) (⌊(T:ℝ)⌋₊:ℤ)).card = ⌊(T:ℝ)⌋₊ + 1 := by
    rw [Int.card_Icc]; omega
  unfold deep
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun y _ => (chain_tail h T y).trans he).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,hc]
  have hn : (↑(⌊(T:ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 2*T := by
    push_cast
    linarith [Nat.floor_le (show 0 ≤ (T:ℝ) from T.2)]
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 6/(T:ℝ)^3)).trans_eq
    (by field_simp; ring)

lemma failure (h : Clocks P N) (hT : 2 ≤ T) :
    P.real {ω | ¬ goodLists (N ω) T (20*(10*budget T))} ≤ 4902 / (T:ℝ)^2 := by
  have he : P.real {ω | ¬ goodLists (N ω) T (20*(10*budget T))} ≤
      P.real (deep N T ∪ largeLists N T) := by
    apply real_event_le
    filter_upwards [all_finite h hT] with ω fin bad
    by_contra hn
    apply bad
    constructor
    · intro y hy hyT hd
      have hle : y.toNat ≤ ⌊(T:ℝ)⌋₊ := Nat.le_floor (by
        rw [← Int.cast_natCast,Int.toNat_of_nonneg hy]; exact hyT)
      exact hn (Or.inl (mem_biUnion (Finset.mem_Icc.mpr ⟨hy,by omega⟩) hd))
    intro i hi a _
    by_cases ha : |(a:ℝ)| ≤ 402 * (T:ℝ) + 8
    · have hb : |a| ≤ (radius T:ℤ) := by
        exact_mod_cast ha.trans (Nat.le_ceil _)
      have hs : small (N ω) T i a (20*(10*budget T)) := by
        by_contra hbad
        exact hn (Or.inr (mem_biUnion (Finset.mem_range.mpr hi)
          (mem_biUnion (Finset.mem_Icc.mpr (abs_le.mp hb)) hbad)))
      obtain ⟨F,hF,hx⟩ := hs
      exact ⟨F,hF,fun _ => hx⟩
    · have hf := fin i hi a
      exact ⟨hf.toFinset,hf.coe_toFinset,fun e => (ha e).elim⟩
  exact he.trans ((measureReal_union_le _ _).trans
    ((add_le_add (deep_bound h hT) (large_bound h hT)).trans_eq (by ring)))

theorem listControl : ListControl.{u} := by
  refine ⟨fun _ _ hn hn' _ _ hs => lists_same hn hn' hs,
    4902, 200*(scale+1), by norm_num, by unfold scale; positivity, ?_⟩
  intro T hT
  obtain ⟨hl,hu⟩ := slice_width hT
  have hm := (budget_spec (x:=(T:ℝ)) (by exact_mod_cast hT)).2.1
  refine ⟨hl,hu,20*(10*budget T),?_,fun _ _ _ _ _ h => ⟨lists_meas h _ _,failure h hT⟩⟩
  push_cast
  linarith

end TetrominoDeposition.LineVariance.SelectedSpacing
