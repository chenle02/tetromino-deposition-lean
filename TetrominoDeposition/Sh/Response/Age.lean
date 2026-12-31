/-
Le Chen. T:sh-order. At a fixed age the gain is square integrable, from the
clocks and the walk alone. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gains.Cost
public import TetrominoDeposition.Sh.ResponseTarget
public import TetrominoDeposition.Endgame.CurvatureClosure
public import TetrominoDeposition.Cell.Uncoloured
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame Endgame.Curvature

universe u

namespace Response

variable {ρ v z p : ℝ} {n : Counts} {s : Time} {X U V : Profile ℝ} {t k : ℕ}

/-- The inputs that reach zero by time s stay within k. -/
def Held (ρ : ℝ) (n : Counts) (s : Time) (k : ℕ) : Prop :=
  ∀ (x : ℤ) (a : ℝ), best ρ n full 0 s x 0 = ↑a → |x| ≤ (k : ℤ)

lemma held (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (hst : s ≤ (t : Time))
    (hk : ∀ q ∈ routes n (marks full) 0 t 0, |q.2.1| ≤ (k : ℤ)) : Held ρ n s k := by
  intro x a h
  have hp := (pathLayer.{0}.2.2.2.2.1 ρ hρ).2 n hn full
  obtain ⟨-, h0, hv, -⟩ := hp.2 s t hst 0
  have hne : best ρ n full s t 0 0 ≠ ⊥ := fun he => by
    rw [he] at h0; exact absurd h0 (by simp)
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hne
  obtain ⟨later, hl⟩ := (((hv 0).2.1 e).mp he.symm).1
  obtain ⟨-, -, hu, -⟩ := hp.2 0 s bot_le 0
  obtain ⟨early, hx⟩ := (((hu x).2.1 a).mp h).1
  obtain ⟨⟨q, hq⟩, -⟩ := ((pathLayer.{0}.2.2.2.1 ρ hρ n hn full 0 s t bot_le hst x 0).1
    (later ++ early) (a + e)).mpr ⟨0, later, early, a, e, hl, hx, rfl, rfl⟩
  exact hk (later ++ early, x, q) hq

lemma run_compare (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n)
    (h : ∀ (x : ℤ) (a : ℝ), best ρ n full 0 s x 0 = ↑a → U x ≤ V x + z) :
    run ρ n full 0 U s 0 ≤ run ρ n full 0 V s 0 + z := by
  obtain ⟨x, a, ha, he⟩ := Gains.run_win hρ hn s 0 U
  have hv := Gains.run_ge hρ hn ha V
  rw [he]
  linarith [h x a ha]

lemma run_agree (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (hk : Held ρ n s k)
    (h : ∀ x : ℤ, |x| ≤ (k : ℤ) → U x = V x) :
    run ρ n full 0 U s 0 = run ρ n full 0 V s 0 := by
  have e₁ := run_compare (z := 0) hρ hn (fun x a ha => (by rw [h x (hk x a ha), add_zero] :
    U x ≤ V x + 0))
  have e₂ := run_compare (z := 0) hρ hn (fun x a ha => (by rw [h x (hk x a ha), add_zero] :
    V x ≤ U x + 0))
  linarith

def spread (k : ℕ) (X : Profile ℝ) : ℝ := ∑ i ∈ Finset.Icc (-(k : ℤ)) k, |X i - X 0|

lemma stays (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (s : Time) (X : Profile ℝ) :
    X 0 ≤ run ρ n full 0 X s 0 := by
  have h := (slabPaths.1 ρ hρ n hn full 0 X 0 0 s le_rfl bot_le).2.2 0
  exact h.1.trans h.2

lemma gain_bound (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (hk : Held ρ n s k) (X : Profile ℝ) :
    |slabGain ρ v n full s 0 X| ≤ run ρ n full 0 0 s 0 + |s * v| + spread k X := by
  have h : run ρ n full 0 X s 0 ≤ run ρ n full 0 0 s 0 + (X 0 + spread k X) := by
    refine run_compare hρ hn fun x a ha => ?_
    have hx : x ∈ Finset.Icc (-(k : ℤ)) k := Finset.mem_Icc.mpr (abs_le.mp (hk x a ha))
    have hs : |X x - X 0| ≤ spread k X :=
      Finset.single_le_sum (f := fun i : ℤ => |X i - X 0|) (fun _ _ => abs_nonneg _) hx
    simp only [Pi.zero_apply]
    linarith [le_abs_self (X x - X 0)]
  have h₀ : 0 ≤ run ρ n full 0 0 s 0 := stays hρ hn s 0
  have h₁ := stays hρ hn s X
  have hp : 0 ≤ spread k X := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Gains.gain_eq, abs_le]
  constructor <;> linarith [neg_abs_le ((s : ℝ) * v), le_abs_self ((s : ℝ) * v)]

lemma flat_le (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (he : exactDepth n) (s : Time) :
    run ρ n full 0 0 s 0 ≤ cellSearch n 0 s 0 := by
  obtain ⟨h₁, h₂⟩ := pathLayer.{0}.2.2.2.2.2.1 ρ hρ n hn full 0 (initialWindow s) 0
  have h := (h₂ he .output).2.2.1
  rw [← h₁] at h
  simp only [zero_mul, sub_zero, abs_zero, add_zero, one_mul] at h
  exact h

section Walk
variable {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0}

lemma step_second (hw : Gaussian.Walk ν d) (i : ℤ) :
    Integrable (fun X : Profile ℝ => (X i - X 0) ^ 2) ν ∧
    (∫ X, (X i - X 0) ^ 2 ∂ν) = i.natAbs * (d : ℝ) := by
  obtain ⟨hi, he⟩ := Gaussian.gauss_second i.natAbs d
  have key (a : ℤ) (e : ∀ X : Profile ℝ, (X (a + i.natAbs) - X a) ^ 2 = (X i - X 0) ^ 2) :
      Integrable (fun X : Profile ℝ => (X i - X 0) ^ 2) ν ∧
      (∫ X, (X i - X 0) ^ 2 ∂ν) = i.natAbs * (d : ℝ) := by
    have hl := Gaussian.walk_segment_law hw a i.natAbs
    have h₁ := hl.integrable_comp hi
    have h₂ := hl.integral_comp hi.aestronglyMeasurable
    refine ⟨h₁.congr (.of_forall e), ?_⟩
    rw [← he, ← h₂]
    exact integral_congr_ae (.of_forall fun X => (e X).symm)
  rcases le_total 0 i with h | h
  · exact key 0 fun X => by rw [show (0 : ℤ) + i.natAbs = i by omega]
  · exact key i fun X => by rw [show i + i.natAbs = 0 by omega]; ring

lemma spread_meas (k : ℕ) : Measurable (spread k) := by
  unfold spread
  fun_prop

lemma spread_second (hw : Gaussian.Walk ν d) (k : ℕ) :
    Integrable (fun X => spread k X ^ 2) ν ∧
    (∫ X, spread k X ^ 2 ∂ν) ≤ (d : ℝ) * (2 * k + 1) ^ 3 := by
  let I := Finset.Icc (-(k : ℤ)) k
  have hc : (I.card : ℝ) = 2 * k + 1 := by
    have : I.card = 2 * k + 1 := by simp only [I, Int.card_Icc]; omega
    rw [this]; push_cast; ring
  have hp (X : Profile ℝ) : spread k X ^ 2 ≤ (2 * k + 1) * ∑ i ∈ I, (X i - X 0) ^ 2 := by
    rw [← hc]
    exact (sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => |X i - X 0|)).trans_eq
      (by simp only [sq_abs])
  have hi : Integrable (fun X : Profile ℝ => (2 * (k : ℝ) + 1) * ∑ i ∈ I, (X i - X 0) ^ 2) ν :=
    (integrable_finsetSum _ fun i _ => (step_second hw i).1).const_mul _
  refine ⟨hi.mono' ((spread_meas k).pow_const 2).aestronglyMeasurable (.of_forall fun X => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hp X
  · refine (integral_mono_of_nonneg (.of_forall fun X => sq_nonneg _) hi
      (.of_forall hp)).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (step_second hw i).1]
    have hs : ∑ i ∈ I, (∫ X : Profile ℝ, (X i - X 0) ^ 2 ∂ν) ≤ ∑ _i ∈ I, (2 * k + 1) * (d : ℝ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [(step_second hw i).2]
      refine mul_le_mul_of_nonneg_right ?_ d.2
      have : i.natAbs ≤ 2 * k + 1 := by have := Finset.mem_Icc.mp hi; omega
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul, hc] at hs
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

end Walk

attribute [local irreducible] spread

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0} {K : Ω → ℕ}
  {g : Ω × Profile ℝ → ℝ}

/-- The clocks as data of the one-cell argument, for its search radius only. -/
def bare (N : Ω → Counts) : LocalData Ω := ⟨N, fun _ => full, 0, fun _ => 1⟩

/-- A measurable version of the gain at zero, equal to it at good counts for every input. -/
structure Reads (ρ v : ℝ) (N : Ω → Counts) (s : Time) (g : Ω × Profile ℝ → ℝ) : Prop where
  meas : Measurable g
  eq : ∀ ω X, good (N ω) → g (ω, X) = slabGain ρ v (N ω) full s 0 X

omit [IsProbabilityMeasure P] in
lemma exists_reads (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (v : ℝ) (s : Time) :
    ∃ g, Reads ρ v N s g := by
  obtain ⟨⟨R, hR, he⟩, -⟩ := slabPaths.2.2.2.2.1 ρ hρ s 0
  refine ⟨fun w => R ((N w.1, full), w.2) - s * v - w.2 0, ?_, fun ω X hn => ?_⟩
  · exact ((hR.comp (((hN.1.comp measurable_fst).prodMk measurable_const).prodMk
      measurable_snd)).sub_const _).sub measurable_snd.eval
  · change R ((N ω, full), X) - s * v - X 0 = _
    rw [he _ _ _ hn, Gains.gain_eq]

lemma radius (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (s : Time) :
    ∃ (t : ℕ) (K : Ω → ℕ), Covers P (bare N) t K ∧
      ∀ r : ℕ, ∀ᵐ ω ∂P, good (N ω) ∧ Held ρ (N ω) s (max (K ω) r) := by
  have hc : MarkedClocks 1 P (bare N).N (bare N).A :=
    all_true (pathLayer.{u}.1 Ω P N hN (1, true) (.inr rfl))
  obtain ⟨t, ht⟩ := exists_nat_ge s
  obtain ⟨K, h⟩ := exists_cover hc t
  refine ⟨t, K, h, fun r => ?_⟩
  filter_upwards [(h.enlarge r).covers] with ω hω
  exact ⟨hω.1, held hρ hω.1 ht hω.2.2⟩

lemma cube_exp (k : ℕ) : (2 * (k : ℝ) + 1) ^ 3 ≤ 6 * Real.exp 1 * Real.exp (2 * k) := by
  have he := Real.pow_div_factorial_le_exp (2 * (k : ℝ) + 1) (by positivity) 3
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial],
    div_le_iff₀ (by norm_num), Real.exp_add] at he
  linarith

lemma spread_joint : Measurable (fun q : ℕ × Profile ℝ => spread q.1 q.2) :=
  measurable_from_prod_countable_right spread_meas

omit [IsProbabilityMeasure P] in
lemma spread_product {t : ℕ} (h : Covers P (bare N) t K) (hw : Gaussian.Walk ν d)
    (F : Ω × Profile ℝ → ℝ) (hF : F = fun w => spread (K w.1) w.2 ^ 2) (hm : Measurable F) :
    Integrable F (P.prod ν) := by
  have hn : AEStronglyMeasurable (fun ω => ∫ X, ‖F (ω, X)‖ ∂ν) P :=
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have e (ω : Ω) : (∫ X, ‖F (ω, X)‖ ∂ν) = ∫ X, spread (K ω) X ^ 2 ∂ν :=
    integral_congr_ae (.of_forall fun X => by
      rw [hF]; exact abs_of_nonneg (sq_nonneg (spread (K ω) X)))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨.of_forall fun ω => by rw [hF]; exact (spread_second hw (K ω)).1, ?_⟩
  refine ((h.exp 2).const_mul ((d : ℝ) * (6 * Real.exp 1))).mono' hn (.of_forall fun ω => ?_)
  rw [e, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun X => sq_nonneg _)]
  refine (spread_second hw (K ω)).2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cube_exp (K ω)) d.2

omit [IsProbabilityMeasure P] in
lemma spread_L2 {t : ℕ} (h : Covers P (bare N) t K) (hw : Gaussian.Walk ν d) :
    MemLp (fun w : Ω × Profile ℝ => spread (K w.1) w.2) 2 (P.prod ν) := by
  have hk : Measurable (fun w : Ω × Profile ℝ => (K w.1, w.2)) :=
    (h.meas.comp measurable_fst).prodMk measurable_snd
  have hm : Measurable (fun w : Ω × Profile ℝ => spread (K w.1) w.2) := spread_joint.comp hk
  have hm' : Measurable (fun w : Ω × Profile ℝ => spread (K w.1) w.2 ^ 2) := hm.pow_const 2
  have hi := spread_product h hw _ rfl hm'
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi

lemma depth_L2 (hN : Clocks P N) (s : Time) :
    MemLp (fun ω => (cellSearch (N ω) 0 s 0 : ℝ)) 2 P := by
  have h := cell_depth hN (show (0 : Time) ≤ s from bot_le) 0
  have hm : AEMeasurable (fun ω => cellSearch (N ω) 0 s 0) P := h.2.1
  have hm' : AEMeasurable (fun ω => (cellSearch (N ω) 0 s 0 : ℝ)) P :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp_aemeasurable hm
  apply (memLp_two_iff_integrable_sq hm'.aestronglyMeasurable).mpr
  have hi : Integrable (fun ω => Real.exp (2 * cellSearch (N ω) 0 s 0)) P := (h.2.2.2.2 2).1
  refine hi.mono' (hm'.pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), two_mul, Real.exp_add, ← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by linarith only [Real.add_one_le_exp (cellSearch (N ω) 0 s 0 : ℝ)]) 2

/-- At a fixed age the gain is square integrable. Only the clocks and the walk are used. -/
lemma gain_L2 (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d)
    (hg : Reads ρ v N s g) : MemLp g 2 (P.prod ν) := by
  obtain ⟨t, K, h, hk⟩ := radius hN hρ s
  have hb := (((depth_L2 hN s).comp_fst ν).add (memLp_const |(s : ℝ) * v|)).add (spread_L2 h hw)
  refine hb.mono' hg.meas.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hk 0),
    Measure.quasiMeasurePreserving_fst.ae (search_event hN)] with w hw' he
  rw [Real.norm_eq_abs, show w = (w.1, w.2) from rfl, hg.eq _ _ hw'.1]
  have := gain_bound (v := v) hρ hw'.1 hw'.2 w.2
  rw [Nat.max_zero] at this
  exact this.trans (add_le_add (add_le_add (flat_le hρ hw'.1 he.2 s) le_rfl) le_rfl)

end Response
end TetrominoDeposition.Sh
