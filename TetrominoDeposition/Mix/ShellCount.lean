/-
Le Chen. L:mix-shells, E:mix-62: few radii fail. The argument of the fixed fraction, for any
process that is independent over the shells. Each shell pays for its farthest failed radius,
and the prices sum to a constant for each radius, so no shell has to be treated apart. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RadiiTarget
public import TetrominoDeposition.Shells.Variables.Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Mix.Counted

open Shells.Variables
open scoped Classical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Band → ℕ → Ω → ℝ} {F κ Z a : ℝ}

/-- The number of pairs of a radius in R and a shell in H that fails there. -/
def failures (V : Band → ℕ → Ω → ℝ) (κ Z : ℝ) (R : Finset ℕ) (H : Finset Band) (ω : Ω) : ℕ :=
  ∑ I ∈ H, countAt R κ Z I fun j => V I j ω

lemma one_factor (R : Finset ℕ) (ha : 0 ≤ a) (I : Band) (x : ℕ → ℝ) :
    factor R κ Z a I x ≤
      1 + ∑ j ∈ R, {j | allowance κ Z I j < x j}.indicator (fun j => weight a I j) j := by
  let E := R.filter fun j => allowance κ Z I j < x j
  have hn : ∀ j ∈ R, 0 ≤ {j | allowance κ Z I j < x j}.indicator (fun j => weight a I j) j :=
    fun _ _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  change Real.exp (a * (E.card:ℝ)) ≤ _
  by_cases h : E.Nonempty
  · obtain ⟨j, hj, hk⟩ := radius_card E (level I) h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
    have hsum := Finset.single_le_sum hn h1
    rw [indicator_of_mem (show j ∈ {j | allowance κ Z I j < x j} from h2)] at hsum
    refine le_trans ?_ (hsum.trans (le_add_of_nonneg_left zero_le_one))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) ha)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa using Finset.sum_nonneg hn

lemma factor_int (hV : ∀ I j, Measurable (V I j)) (ha : 0 ≤ a) (R : Finset ℕ) (I : Band) :
    Integrable (fun ω => factor R κ Z a I fun j => V I j ω) P := by
  refine Integrable.of_bound ((measurable_factor R κ Z a I).comp
    (Measurable.of_eval (hV I))).aestronglyMeasurable (Real.exp (a * R.card)) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (show 0 ≤ factor R κ Z a I _ from (Real.exp_pos _).le)]
  exact factor_ceiling R ha I _

/-- The exponential moment of the count in one shell. -/
lemma factor_avg (hF : 0 < F) (hκ : 0 < κ) (ha : 0 ≤ a) : ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (V : Band → ℕ → Ω → ℝ), (∀ I j, Measurable (V I j)) →
      (∀ I y, 1 ≤ y → P.real {ω | ∃ j, y < V I j ω} ≤ F * Real.exp (-y)) →
        ∀ Z, Z₀ ≤ Z → ∀ (R : Finset ℕ) (I : Band),
          (∫ ω, factor R κ Z a I (fun j => V I j ω) ∂P) ≤ Real.exp (perBand R I) := by
  obtain ⟨Z₀, h₀, hbudget⟩ := tail_budget hF one_pos hκ a
  refine ⟨Z₀, h₀, ?_⟩
  intro Ω _ P _ V hV ht Z hZ R I
  let T := fun j => {ω | allowance κ Z I j < V I j ω}
  let g := fun j => (T j).indicator (fun _ => weight a I j)
  have hm (j) : MeasurableSet (T j) := measurableSet_lt measurable_const (hV I j)
  have hi (j) : Integrable (g j) P := (integrable_const _).indicator (hm j)
  have hs := integrable_finsetSum R (fun j _ => hi j)
  refine (integral_mono (factor_int hV ha R I) ((integrable_const (1:ℝ)).add hs)
    (fun ω => one_factor R ha I fun j => V I j ω)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hs, integral_const,
    integral_finsetSum _ (fun j _ => hi j)]
  simp only [probReal_univ, one_smul]
  rw [add_comm]
  refine le_trans (add_le_add ?_ le_rfl) (Real.add_one_le_exp _)
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [g]
  rw [integral_indicator_const _ (hm j), smul_eq_mul]
  have h1 : P.real (T j) ≤ F * Real.exp (-1 * allowance κ Z I j) := by
    rw [neg_one_mul]
    have hs' : T j ⊆ {ω | ∃ j', allowance κ Z I j < V I j' ω} := fun ω h => ⟨j, h⟩
    exact (measureReal_mono hs').trans
      (ht I _ (allowance_lower hκ (h₀.trans hZ) I j))
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (hbudget Z hZ I j)

omit [MeasurableSpace Ω] in
lemma moment_prod (R : Finset ℕ) (H : Finset Band) (ω : Ω) :
    Real.exp (a * failures V κ Z R H ω) = ∏ I ∈ H, factor R κ Z a I fun j => V I j ω := by
  simp only [failures, Nat.cast_sum, Finset.mul_sum, Real.exp_sum, factor]

lemma moment_int (hV : ∀ I j, Measurable (V I j)) (ha : 0 ≤ a) (R : Finset ℕ) (H : Finset Band) :
    Integrable (fun ω => Real.exp (a * failures V κ Z R H ω)) P := by
  simp_rw [moment_prod]
  refine Integrable.of_bound (Finset.measurable_fun_prod H fun I _ =>
    (measurable_factor R κ Z a I).comp (Measurable.of_eval (hV I))).aestronglyMeasurable
    (∏ _I ∈ H, Real.exp (a * R.card)) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (show 0 ≤ ∏ I ∈ H, factor R κ Z a I fun j => V I j ω from
    Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun I _ => factor_ceiling R ha I _

omit [IsProbabilityMeasure P] in
lemma moment_avg (hV : ∀ I j, Measurable (V I j)) (hind : iIndepFun (fun I ω j => V I j ω) P)
    {R : Finset ℕ} (hb : ∀ I, (∫ ω, factor R κ Z a I (fun j => V I j ω) ∂P) ≤
      Real.exp (perBand R I)) (H : Finset Band) :
    (∫ ω, Real.exp (a * failures V κ Z R H ω) ∂P) ≤ Real.exp R.card := by
  have hi := hind.precomp (Subtype.val_injective (p := (· ∈ H)))
  have hx := hi.integral_fun_prod_comp (X := fun (I : H) ω j => V I.val j ω)
    (f := fun I : H => factor R κ Z a I.val)
    (fun I => (Measurable.of_eval (hV I)).aemeasurable)
    (fun I => (measurable_factor R κ Z a I).aestronglyMeasurable)
  let g := fun I ω => factor R κ Z a I fun j => V I j ω
  have hs (ω) : Real.exp (a * failures V κ Z R H ω) = ∏ i : H, g i.val ω :=
    (moment_prod R H ω).trans (Finset.prod_coe_sort H (fun i => g i ω)).symm
  simp_rw [hs]
  refine le_trans hx.le ((Finset.prod_coe_sort H (fun i => ∫ ω, g i ω ∂P)).le.trans ?_)
  refine le_trans ?_ (Real.exp_le_exp.mpr (sum_perBand R H))
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    fun I _ => hb I

omit [MeasurableSpace Ω] in
/-- If more than a fraction η of the radii fail, then some finite set of shells has that many
failures. -/
lemma many_failures {η : ℝ} (R : Finset ℕ) {ω : Ω}
    (h : ¬ ∃ J₀ : Finset ℕ, J₀ ⊆ R ∧ (J₀.card : ℝ) ≤ η * R.card ∧
      ∀ j ∈ R, j ∉ J₀ → ∀ I, V I j ω ≤ shellAllowance κ Z (radius j) (span I)) :
    ∃ H, η * R.card < failures V κ Z R H ω := by
  let E := R.filter fun j => ∃ I, allowance κ Z I j < V I j ω
  have hE : η * R.card < E.card := by
    by_contra hn
    refine h ⟨E, Finset.filter_subset _ _, not_lt.1 hn, fun j hj hjE I => ?_⟩
    by_contra hI
    exact hjE (Finset.mem_filter.2 ⟨hj, I, not_le.1 hI⟩)
  let T := fun I => R.filter fun j => allowance κ Z I j < V I j ω
  have hw : ∀ j : E, ∃ I, j.val ∈ T I := fun j => by
    obtain ⟨hj, I, hI⟩ := Finset.mem_filter.1 j.property
    exact ⟨I, Finset.mem_filter.2 ⟨hj, hI⟩⟩
  let H := E.attach.image fun j => (hw j).choose
  have hs : E ⊆ H.biUnion T := fun j hj => Finset.mem_biUnion.2 ⟨(hw ⟨j, hj⟩).choose,
    Finset.mem_image.2 ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩, (hw ⟨j, hj⟩).choose_spec⟩
  have hc : E.card ≤ failures V κ Z R H ω :=
    (Finset.card_le_card hs).trans (Finset.card_biUnion_le (s := H) (t := T))
  exact ⟨H, hE.trans_le (by exact_mod_cast hc)⟩

omit [MeasurableSpace Ω] in
lemma failures_mono (R : Finset ℕ) (ω : Ω) : Monotone fun H => failures V κ Z R H ω :=
  fun _ _ h => Finset.sum_le_sum_of_subset h

/-- The bound in terms of the number of radii. -/
lemma excess_tail (hV : ∀ I j, Measurable (V I j)) (hind : iIndepFun (fun I ω j => V I j ω) P)
    (ha : 0 ≤ a) {R : Finset ℕ} {η : ℝ}
    (hb : ∀ I, (∫ ω, factor R κ Z a I (fun j => V I j ω) ∂P) ≤ Real.exp (perBand R I)) :
    P.real {ω | ¬ ∃ J₀ : Finset ℕ, J₀ ⊆ R ∧ (J₀.card : ℝ) ≤ η * R.card ∧
      ∀ j ∈ R, j ∉ J₀ → ∀ I, V I j ω ≤ shellAllowance κ Z (radius j) (span I)} ≤
        Real.exp ((1 - a * η) * R.card) := by
  let O := fun H => {ω | η * R.card < (failures V κ Z R H ω : ℝ)}
  have hO : Monotone O := fun H H' h ω hω => by
    have h1 : failures V κ Z R H ω ≤ failures V κ Z R H' ω := failures_mono R ω h
    exact lt_of_lt_of_le (show η * R.card < (failures V κ Z R H ω : ℝ) from hω)
      (Nat.cast_le.2 h1)
  have hsub : {ω | ¬ ∃ J₀ : Finset ℕ, J₀ ⊆ R ∧ (J₀.card : ℝ) ≤ η * R.card ∧
      ∀ j ∈ R, j ∉ J₀ → ∀ I, V I j ω ≤ shellAllowance κ Z (radius j) (span I)} ⊆ ⋃ H, O H :=
    fun ω h => mem_iUnion.2 (many_failures R h)
  refine (measureReal_mono hsub).trans ?_
  apply ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
  rw [hO.directed_le.measure_iUnion]
  refine iSup_le fun H => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (Real.exp_pos _).le).mpr ?_
  let b := Real.exp (a * (η * R.card))
  have ht := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
    (fun _ => (Real.exp_pos _).le)) (moment_int (P := P) (κ := κ) (Z := Z) hV ha R H) b
  have hs : O H ⊆ {ω | b ≤ Real.exp (a * failures V κ Z R H ω)} :=
    fun _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt h) ha)
  refine (measureReal_mono hs).trans ?_
  rw [show (1 - a * η) * R.card = R.card - a * (η * R.card) by ring, Real.exp_sub,
    le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact ht.trans (moment_avg hV hind hb H)

end TetrominoDeposition.Mix.Counted

namespace TetrominoDeposition.Mix

open Shells.Variables Counted

universe v

/-- **L:mix-shells**, E:mix-62. -/
theorem uniformShellCount : UniformShellCount.{v} := by
  intro F κ hF hκ
  have hF0 : 0 < F := by linarith
  refine ⟨?_, ?_⟩
  · intro ξ e η J hξ hξe hη _ hJ
    let c := (e - ξ) / Real.log 2
    have hc : 0 < c := div_pos (by linarith) (Real.log_pos (by norm_num))
    let q := (J + 1) / c
    have hq : 0 < q := by positivity
    let a := (1 + q) / η
    have ha : 0 < a := by positivity
    obtain ⟨Z₀, hZ₀, hb⟩ := factor_avg.{v} hF0 hκ ha.le
    refine ⟨Z₀, max 2 (Real.exp q), hZ₀, le_max_left _ _, ?_⟩
    intro Ω _ P _ V hV hind ht Z n hZ hn
    have hn1 : 1 ≤ n := by linarith [(le_max_left 2 (Real.exp q)).trans hn]
    have hn0 : 0 < n := by linarith
    have hlog : q ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 ((le_max_right _ _).trans hn)
    refine (excess_tail (a := a) hV hind ha.le fun I => hb Ω P V hV ht Z hZ _ I).trans ?_
    rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp,
      show 1 - a * η = -q by simp only [a]; rw [div_mul_cancel₀ _ hη.ne']; ring]
    calc -q * (indices ξ e n).card ≤ -q * (c * Real.log n - 1) :=
          mul_le_mul_of_nonpos_left (indices_size hξ hξe hn1) (by linarith)
      _ = -(J + 1) * Real.log n + q := by simp only [q]; field_simp; ring
      _ ≤ _ := by linarith
  · intro Ω _ P _ V ht Z I i hZ
    have hr : 1 ≤ radius i := one_le_pow₀ (by norm_num)
    have h1 : 1 ≤ Z * radius i ^ κ :=
      one_le_mul_of_one_le_of_one_le hZ (Real.one_le_rpow hr hκ.le)
    refine (measureReal_mono ?_).trans (ht _ h1)
    rintro ω ⟨j, hj, hlt⟩
    refine ⟨j, lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (radius_pos i).le ?_ hκ.le) (by linarith)) hlt⟩
    exact ((le_div_iff₀ (radius_pos (level I))).2 hj).trans (le_max_right _ _)

end TetrominoDeposition.Mix
