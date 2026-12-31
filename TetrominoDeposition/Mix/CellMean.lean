/-
Le Chen. The mean weight of one cell is at most 4/5, for every sticky fraction from one half
on. Then all paths from one output wait a fixed share of the time, up to an exponentially
small probability: L:power-waits. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Mix.CellFactor
public import TetrominoDeposition.Cell.PoissonFactorial
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Mix

open Graphical Cell Retention

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {a b r s : Time} {i j y z d : ℤ}
  {M k : ℕ}

omit [IsProbabilityMeasure P] in
lemma rise_law (h : Clocks P N) (i : ℤ) (hab : a ≤ b) (m : ℕ) :
    P.real {ω | N ω i a + m ≤ N ω i b} ≤ (poissonMeasure (b-a)).real (Ici m) := by
  have hl := h.2.2.2.2 i a b hab
  have hm : Measurable fun ω => N ω i b - N ω i a := h.1.eval.eval.sub h.1.eval.eval
  rw [measureReal_def,measureReal_def,← hl.map_eq,Measure.map_apply hm measurableSet_Ici]
  refine ENNReal.toReal_mono ?_ (measure_mono fun ω hω => ?_)
  · rw [← Measure.map_apply hm measurableSet_Ici,hl.map_eq]
    exact measure_ne_top _ _
  · have : N ω i a + m ≤ N ω i b := hω
    change m ≤ N ω i b - N ω i a
    omega

omit [IsProbabilityMeasure P] in
lemma rise_one (h : Clocks P N) (i : ℤ) (hab : a ≤ b) :
    P.real {ω | N ω i a < N ω i b} ≤ (b:ℝ) - a := by
  have := (rise_law h i hab 1).trans (poisson_factorial (b-a) 1)
  simpa [NNReal.coe_sub hab] using this

omit [IsProbabilityMeasure P] in
lemma rise_two (h : Clocks P N) (i : ℤ) (hab : a ≤ b) :
    P.real {ω | N ω i a + 2 ≤ N ω i b} ≤ ((b:ℝ) - a)^2 := by
  have := (rise_law h i hab 2).trans (poisson_factorial (b-a) 2)
  rw [NNReal.coe_sub hab] at this
  refine this.trans ?_
  norm_num [Nat.factorial]
  linarith [sq_nonneg ((b:ℝ)-a)]

omit [IsProbabilityMeasure P] in
lemma rise_unit (h : Clocks P N) (i : ℤ) :
    P.real {ω | N ω i 0 < N ω i 1} ≤ 25/36 := by
  have hs := (rise_law h i (zero_le_one : (0:Time) ≤ 1) 1)
  refine hs.trans ?_
  have hc : (Ici 1 : Set ℕ) = {0}ᶜ := by
    ext m
    simp [Nat.one_le_iff_ne_zero]
  rw [hc,probReal_compl_eq_one_sub (measurableSet_singleton 0),poissonMeasure_real_singleton]
  have he : (11:ℝ)/36 ≤ Real.exp (-1) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith [Real.exp_one_lt_d9]
  simp
  linarith

lemma path_rise (a b : Time) : MeasurableSet {f : Time → ℕ | f a < f b} :=
  measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)

lemma rise_both (h : Clocks P N) (hij : i ≠ j) (hab : a ≤ b) :
    P.real {ω | N ω i a < N ω i b ∧ N ω j a < N ω j b} ≤ ((b:ℝ) - a)^2 := by
  have hi := (h.2.2.1.indepFun hij).measure_inter_preimage_eq_mul _ _
    (path_rise a b) (path_rise a b)
  have he : P.real {ω | N ω i a < N ω i b ∧ N ω j a < N ω j b} =
      P.real {ω | N ω i a < N ω i b} * P.real {ω | N ω j a < N ω j b} := by
    rw [measureReal_def,measureReal_def,measureReal_def,← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal hi
  rw [he,sq]
  have hd : 0 ≤ (b:ℝ) - a := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  exact mul_le_mul (rise_one h i hab) (rise_one h j hab) measureReal_nonneg hd

lemma window_length (hM : 0 < M) {m : ℕ} (hm : m < M) :
    lowEnd M m ≤ highEnd M m ∧ (highEnd M m : ℝ) - lowEnd M m ≤ 2/M := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  constructor
  · refine le_min ?_ (lowEnd_le hm)
    unfold lowEnd
    gcongr
    omega
  · have : (highEnd M m : ℝ) ≤ ((m+2 : ℕ) : ℝ)/M := by
      exact_mod_cast (min_le_left _ _ : highEnd M m ≤ ((m+2 : ℕ) : Time)/M)
    have e : (lowEnd M m : ℝ) = (m:ℝ)/M := by simp [lowEnd]
    rw [e]
    refine (sub_le_sub_right this _).trans_eq ?_
    rw [← sub_div]
    congr 1
    push_cast
    ring

lemma pair_prob (h : Clocks P N) (hM : 0 < M) {m : ℕ} (hm : m < M) (y : ℤ) :
    P.real {ω | pairIn (N ω) M m y} ≤ 12/(M:ℝ)^2 := by
  obtain ⟨hab,hd⟩ := window_length hM hm
  have h₀ : 0 ≤ (highEnd M m : ℝ) - lowEnd M m := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hs : ((highEnd M m : ℝ) - lowEnd M m)^2 ≤ 4/(M:ℝ)^2 := by
    refine (pow_le_pow_left₀ h₀ hd 2).trans_eq ?_
    rw [div_pow]
    norm_num
  have h₁ := (rise_two h y hab).trans hs
  have h₂ := (rise_both h (show y ≠ y+1 by omega) hab).trans hs
  have h₃ := (rise_both h (show y ≠ y-1 by omega) hab).trans hs
  have hsub : {ω | pairIn (N ω) M m y} ⊆
      {ω | N ω y (lowEnd M m) + 2 ≤ N ω y (highEnd M m)} ∪
      ({ω | N ω y (lowEnd M m) < N ω y (highEnd M m) ∧
          N ω (y+1) (lowEnd M m) < N ω (y+1) (highEnd M m)} ∪
        {ω | N ω y (lowEnd M m) < N ω y (highEnd M m) ∧
          N ω (y-1) (lowEnd M m) < N ω (y-1) (highEnd M m)}) := by
    rintro ω (h|⟨h,h'|h'⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h,h'⟩)
    · exact Or.inr (Or.inr ⟨h,h'⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ ((measureReal_union_le _ _).trans (add_le_add h₂ h₃))).trans_eq ?_))
  ring

lemma crowd_prob (h : Clocks P N) (hM : 0 < M) (y : ℤ) :
    P.real {ω | crowdIn (N ω) M y} ≤ 13/M := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hsub : {ω | crowdIn (N ω) M y} ⊆ {ω | N ω y 0 < N ω y (1/M)} ∪
      ⋃ m ∈ Finset.range M, {ω | pairIn (N ω) M m y} := by
    rintro ω (h|⟨m,hm,h⟩)
    · exact Or.inl h
    · exact Or.inr (mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hm)) h)
  have h₁ : P.real {ω | N ω y 0 < N ω y (1/M)} ≤ 1/M := by
    simpa using rise_one h y (bot_le : (0:Time) ≤ 1/M)
  have h₂ : P.real (⋃ m ∈ Finset.range M, {ω | pairIn (N ω) M m y}) ≤ 12/M := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun m hm =>
      pair_prob h hM (Finset.mem_range.mp hm) y).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq ?_))
  ring

def between (y z : ℤ) : Finset ℤ := if y ≤ z then Finset.Ico y z else Finset.Ioc z y

lemma between_card (y z : ℤ) : (between y z).card = (z-y).natAbs := by
  unfold between
  split <;> simp <;> omega

lemma reach_prob (h : Clocks P N) (y z : ℤ) :
    P.real {ω | reach (N ω) 0 1 y z} ≤ (25/36)^(z-y).natAbs := by
  have he : {ω | reach (N ω) 0 1 y z} ⊆
      ⋂ i ∈ between y z, (fun ω => N ω i) ⁻¹' {f | f 0 < f 1} := by
    intro ω hω
    refine mem_iInter₂.mpr fun i hi => hω i ?_
    unfold between at hi
    split at hi <;> simp at hi <;> omega
  refine (measureReal_mono he).trans ?_
  rw [measureReal_def,h.2.2.1.measure_inter_preimage_eq_mul _ (fun _ _ => path_rise 0 1),
    ENNReal.toReal_prod,← between_card,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i _ => rise_unit h i

end TetrominoDeposition.Mix
