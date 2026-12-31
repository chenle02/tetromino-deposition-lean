/- Le Chen. The part without a model. The number of radii at which some band exceeds
its allowance. Book, Chapter 16. The weights, the tail budget and the farthest failure are copied
from Shells/Variables/BandWeights, Allowance, Farthest and Counting. The moments follow
FactorMoment, ProductMoment and Excess there, for arrays in place of readers and a tail at one
radius at a time. -/
module

public import TetrominoDeposition.Exchange.OptionsBandCountTarget
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Exchange

open Shells.Variables

namespace BandCount

/-- Difference of two dyadic exponents, without a choice of orientation. -/
def gap (k j : ℕ) := k - j + (j - k)

def decay (I : Band) (j : ℕ) := Real.exp (-(gap (level I) j : ℝ))

private def code (j : ℕ) (I : Band) : Bool × Bool × Bool :=
  (I.1, decide (I.2 = 0), decide (level I ≤ j))

lemma gap_fiber (F : Finset Band) (j k : ℕ) :
    (F.filter (fun I => gap (level I) j = k)).card ≤ 8 := by
  let T : Finset (Bool × Bool × Bool) := Finset.univ
  have ht : T.card = 8 := by simp [T]
  unfold gap level
  refine le_trans (Finset.card_le_card_of_injOn (t := T) (code j)
    (fun _ _ => Finset.mem_univ _) ?_) ht.le
  rintro ⟨s,a⟩ ha ⟨t,b⟩ hb he
  simp [code,level] at he
  simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
  exact Prod.ext he.1 (by dsimp; omega)

lemma sum_decay_range (n : ℕ) :
    (∑ k ∈ Finset.range n, Real.exp (-(k:ℝ))) + 2 * Real.exp (-(n:ℝ)) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, neg_add, Real.exp_add]
    have h : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos (-(n:ℝ))).le]

/-- Uniform in the finite set. Both unit shells on each side are included. -/
lemma sum_decay (F : Finset Band) (j : ℕ) :
    ∑ I ∈ F, decay I j ≤ 16 := by
  let g := fun I : Band => gap (level I) j
  let n := F.sup g + 1
  have h : ∀ I ∈ F, g I ∈ Finset.range n := fun _ hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hi))
  rw [← Finset.sum_fiberwise_of_maps_to h (fun I => decay I j)]
  calc
    _ ≤ ∑ k ∈ Finset.range n, 8 * Real.exp (-(k:ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      let E := F.filter (fun I => g I = k)
      have he : (E.card : ℝ) ≤ 8 := by exact_mod_cast gap_fiber F j k
      calc
        _ = ∑ _I ∈ E, Real.exp (-(k:ℝ)) := by
          apply Finset.sum_congr rfl
          intro I hi
          exact congrArg (fun l : ℕ => Real.exp (-(l:ℝ))) (Finset.mem_filter.mp hi).2
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith [sum_decay_range n, Real.exp_pos (-(n:ℝ))]

lemma radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

lemma ratio_gap (k j : ℕ) :
    max (radius k / radius j) (radius j / radius k) = radius (gap k j) := by
  have step : ∀ a b : ℕ, a ≤ b →
      radius a / radius b ≤ radius b / radius a ∧
      radius b / radius a = radius (b-a) := by
    intro a b h
    have ha := radius_pos a
    have hb := radius_pos b
    have hab : radius a ≤ radius b := pow_le_pow_right₀ (by norm_num) h
    exact ⟨(div_le_one_of_le₀ hab hb.le).trans (one_le_div ha |>.mpr hab),
      (pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) h).symm⟩
  rcases le_total k j with h|h
  · rw [max_eq_right (step _ _ h).1, (step _ _ h).2, gap, Nat.sub_eq_zero_of_le h, zero_add]
  · rw [max_eq_left (step _ _ h).1, (step _ _ h).2, gap, Nat.sub_eq_zero_of_le h, add_zero]

lemma allowance_eq (ρ Z : ℝ) (I : Band) (j : ℕ) :
    allowance ρ Z I j =
      Z * Real.exp ((gap (level I) j : ℝ) * (Real.log 2 * ρ)) := by
  unfold allowance span
  rw [ratio_gap, Real.rpow_def_of_pos (radius_pos _)]
  simp only [radius, Real.log_pow, mul_assoc]

lemma allowance_lower {ρ Z : ℝ} (hρ : 0 < ρ) (hZ : 1 ≤ Z) (I : Band) (j : ℕ) :
    1 ≤ allowance ρ Z I j := by
  rw [allowance_eq]
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact one_le_mul_of_one_le_of_one_le hZ (Real.one_le_exp_iff.mpr (by positivity))

/-- Choose Z before the shell, the radius and the size. The exponential
in the allowable value pays for the weight at the farthest failure. -/
lemma tail_budget {C c ρ : ℝ} (hC : 0 < C) (hc : 0 < c) (hρ : 0 < ρ) (A : ℝ) :
    ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧ ∀ Z, Z₀ ≤ Z → ∀ I j,
      C * Real.exp (-c * allowance ρ Z I j) *
        Real.exp (A * (2 * (gap (level I) j : ℝ) + 1)) ≤ decay I j / 16 := by
  let b := Real.log 2 * ρ
  have hb : 0 < b := mul_pos (Real.log_pos (by norm_num)) hρ
  let Z₀ := max 1 (max ((Real.log (16*C) + A)/c) ((2*A+1)/(c*b)))
  refine ⟨Z₀, le_max_left _ _, ?_⟩
  intro Z hZ I j
  obtain ⟨hz,ht,hg⟩ := (max_le_iff.mp hZ).imp_right max_le_iff.mp
  have a := (div_le_iff₀ hc).mp ht
  have u := (div_le_iff₀ (mul_pos hc hb)).mp hg
  let k : ℝ := gap (level I) j
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k*b))
    (mul_pos hc (zero_lt_one.trans_le hz)).le
  rw [allowance_eq, le_div_iff₀ (by norm_num : (0:ℝ)<16)]
  rw [show C * Real.exp (-c * (Z * Real.exp (k * b))) * Real.exp (A * (2*k+1)) * 16 =
      16*C * Real.exp (-c * (Z * Real.exp (k*b))) * Real.exp (A * (2*k+1)) by ring]
  rw [← Real.exp_log (mul_pos (by norm_num : (0:ℝ)<16) hC),
    ← Real.exp_add, ← Real.exp_add]
  change Real.exp _ ≤ Real.exp (-k)
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left u hk]

lemma radius_card (F : Finset ℕ) (l : ℕ) (hne : F.Nonempty) :
    ∃ j ∈ F, F.card ≤ 2 * gap l j + 1 := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image F (gap l) hne
  refine ⟨j,hj,?_⟩
  have hs : F ⊆ Finset.Icc (l - gap l j) (l + gap l j) := by
    intro i hi
    have h := hmax i hi
    rw [Finset.mem_Icc]
    unfold gap at *
    omega
  apply (Finset.card_le_card hs).trans
  rw [Nat.card_Icc]
  omega

lemma indices_size (hd : 0 < d) (hde : d < e) (hn : 1 ≤ n) :
    ((e-d)/Real.log 2) * Real.log n - 1 ≤ ((indices d e n).card : ℝ) := by
  let x := d * Real.log n / Real.log 2
  let y := e * Real.log n / Real.log 2
  have h := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hd.le (Real.log_nonneg hn)) h.le
  have hxy : x ≤ y :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hde.le (Real.log_nonneg hn)) h.le
  have hc := Nat.ceil_lt_add_one hx
  have hf := Nat.lt_floor_add_one y
  have hl : (⌈x⌉₊ : ℝ) < ((⌊y⌋₊ + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hs : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1 := Nat.le_of_lt_succ (by exact_mod_cast hl)
  rw [indices, Nat.card_Ico, Nat.cast_sub hs, Nat.cast_add, Nat.cast_one,
    show (e-d)/Real.log 2 * Real.log n = y-x by unfold x y;ring]
  linarith

open scoped Classical

/-- The number of radii in R at which the band I exceeds its allowance. -/
def countAt (R : Finset ℕ) (r Z : ℝ) (I : Band) (x : ℕ → ℝ) : ℕ :=
  (R.filter fun j => allowance r Z I j < x j).card

def weight (A : ℝ) (I : Band) (j : ℕ) := Real.exp (A * (2 * (gap (level I) j : ℝ) + 1))

def factor (R : Finset ℕ) (r Z A : ℝ) (I : Band) (x : ℕ → ℝ) : ℝ :=
  Real.exp (A * countAt R r Z I x)

lemma measurable_factor (R : Finset ℕ) (r Z A : ℝ) (I : Band) :
    Measurable (factor R r Z A I) := by
  have h : Measurable (countAt R r Z I) := by
    unfold countAt
    simp only [Finset.card_filter]
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j))
      measurable_const measurable_const
  unfold factor
  fun_prop

lemma factor_ceiling (R : Finset ℕ) {r Z A : ℝ} (hA : 0 ≤ A) (I : Band) (x : ℕ → ℝ) :
    factor R r Z A I x ≤ Real.exp (A * R.card) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hA)

variable {Ω : Type*} {V : Band → ℕ → Ω → ℝ}

/-- The farthest failed radius pays for all of them. -/
lemma factor_bound (R : Finset ℕ) (r Z : ℝ) {A : ℝ} (hA : 0 ≤ A) (I : Band) (z : Ω) :
    factor R r Z A I (fun j => V I j z) ≤
      1 + ∑ j ∈ R, {z | allowance r Z I j < V I j z}.indicator (fun _ => weight A I j) z := by
  let F := R.filter fun j => allowance r Z I j < V I j z
  have hn : ∀ j ∈ R, 0 ≤ {z | allowance r Z I j < V I j z}.indicator (fun _ => weight A I j) z :=
    fun _ _ => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  change Real.exp (A * (F.card:ℝ)) ≤ _
  by_cases h : F.Nonempty
  · obtain ⟨j,hj,hk⟩ := radius_card F (level I) h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
    have hsum := Finset.single_le_sum hn h1
    rw [indicator_of_mem (show z ∈ {z | allowance r Z I j < V I j z} from h2)] at hsum
    refine le_trans ?_ (hsum.trans (le_add_of_nonneg_left zero_le_one))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hA)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa using Finset.sum_nonneg hn

def perBand (R : Finset ℕ) (I : Band) := ∑ j ∈ R, decay I j / 16

lemma sum_perBand (R : Finset ℕ) (F : Finset Band) : ∑ I ∈ F, perBand R I ≤ R.card := by
  unfold perBand
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _j ∈ R, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_div,div_le_iff₀ (by norm_num : (0:ℝ) < 16),one_mul]
      exact sum_decay F j
    _ = _ := by simp

/-- The failures charged to the bands of F. -/
def charges (V : Band → ℕ → Ω → ℝ) (r Z : ℝ) (R : Finset ℕ) (F : Finset Band) (z : Ω) : ℕ :=
  ∑ I ∈ F, countAt R r Z I fun j => V I j z

lemma charges_mono (r Z : ℝ) (R : Finset ℕ) (z : Ω) :
    Monotone fun F => charges V r Z R F z :=
  fun _ _ h => Finset.sum_le_sum_of_subset h

lemma moment_eq (r Z A : ℝ) (R : Finset ℕ) (F : Finset Band) (z : Ω) :
    Real.exp (A * (charges V r Z R F z : ℝ)) =
      ∏ I ∈ F, factor R r Z A I fun j => V I j z := by
  simp only [charges,Nat.cast_sum,Finset.mul_sum,Real.exp_sum,factor]

/-- Finitely many bands already have as many charges as there are failed radii. -/
lemma count_charges (r Z : ℝ) (R : Finset ℕ) (z : Ω) :
    ∃ F, (R.filter fun j => ∃ I, allowance r Z I j < V I j z).card ≤ charges V r Z R F z := by
  let E := R.filter fun j => ∃ I, allowance r Z I j < V I j z
  let S := fun I => R.filter fun j => allowance r Z I j < V I j z
  have hw : ∀ j : E, ∃ I, j.val ∈ S I := by
    intro j
    obtain ⟨hj,I,hI⟩ := Finset.mem_filter.mp j.property
    exact ⟨I,Finset.mem_filter.mpr ⟨hj,hI⟩⟩
  let F := E.attach.image fun j => (hw j).choose
  have hs : E ⊆ F.biUnion S := by
    intro j hj
    let i : E := ⟨j,hj⟩
    exact Finset.mem_biUnion.mpr ⟨(hw i).choose,
      Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩,(hw i).choose_spec⟩
  exact ⟨F,(Finset.card_le_card hs).trans (Finset.card_biUnion_le (s := F) (t := S))⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma factor_mean {C c r A : ℝ} (hC : 0 < C) (hc : 0 < c) (hr : 0 < r) (hA : 0 ≤ A) :
    ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧ ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (V : Band → ℕ → Ω → ℝ), (∀ I j, Measurable (V I j)) →
      (∀ I j y, 1 ≤ y → P.real {z | y < V I j z} ≤ C * Real.exp (-c*y)) →
      ∀ Z, Z₀ ≤ Z → ∀ (R : Finset ℕ) I,
        (∫ z, factor R r Z A I (fun j => V I j z) ∂P) ≤ Real.exp (perBand R I) := by
  obtain ⟨Z₀,h₀,hbudget⟩ := tail_budget hC hc hr A
  refine ⟨Z₀,h₀,?_⟩
  intro Ω _ P _ V hV ht Z hZ R I
  have hm (j) : MeasurableSet {z | allowance r Z I j < V I j z} :=
    measurableSet_lt measurable_const (hV I j)
  have hi (j) : Integrable ({z | allowance r Z I j < V I j z}.indicator
      fun _ => weight A I j) P := (integrable_const _).indicator (hm j)
  have hs := integrable_finsetSum R (fun j _ => hi j)
  have hf : Integrable (fun z => factor R r Z A I fun j => V I j z) P := by
    refine Integrable.of_bound ((measurable_factor R r Z A I).comp
      (Measurable.of_eval (hV I))).aestronglyMeasurable (Real.exp (A*R.card)) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (show 0 ≤ factor R r Z A I _ from (Real.exp_pos _).le)]
    exact factor_ceiling R hA I _
  apply (integral_mono hf ((integrable_const (1:ℝ)).add hs) (factor_bound R r Z hA I)).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hs,integral_const,integral_finsetSum _ (fun j _ => hi j)]
  simp only [probReal_univ,one_smul]
  rw [add_comm]
  refine le_trans (add_le_add ?_ (le_refl _)) (Real.add_one_le_exp _)
  apply Finset.sum_le_sum
  intro j _
  rw [integral_indicator_const _ (hm j),smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (ht I j _ (allowance_lower hr (h₀.trans hZ) I j))
    (show 0 ≤ weight A I j from (Real.exp_pos _).le)).trans (hbudget Z hZ I j)

lemma moment_integrable (hV : ∀ I j, Measurable (V I j)) {r Z A : ℝ} (hA : 0 ≤ A)
    (R : Finset ℕ) (F : Finset Band) :
    Integrable (fun z => Real.exp (A * (charges V r Z R F z : ℝ))) P := by
  simp only [moment_eq]
  refine Integrable.of_bound (Finset.measurable_fun_prod F fun I _ =>
    (measurable_factor R r Z A I).comp (Measurable.of_eval (hV I))).aestronglyMeasurable
    (∏ _i ∈ F, Real.exp (A * R.card)) ?_
  filter_upwards with z
  rw [← moment_eq,Real.norm_of_nonneg (Real.exp_pos _).le,moment_eq]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun i _ => factor_ceiling R hA i _)

omit [IsProbabilityMeasure P] in
/-- Independence over the bands is used here only. -/
lemma moment_bound (hV : ∀ I j, Measurable (V I j)) (hi : iIndepFun (fun I z j => V I j z) P)
    {r Z A : ℝ} {R : Finset ℕ}
    (hb : ∀ I, (∫ z, factor R r Z A I (fun j => V I j z) ∂P) ≤ Real.exp (perBand R I))
    (F : Finset Band) :
    (∫ z, Real.exp (A * (charges V r Z R F z : ℝ)) ∂P) ≤ Real.exp R.card := by
  have hx := (hi.precomp (Subtype.val_injective (p := (· ∈ F)))).integral_fun_prod_comp
    (X := fun (I : F) z j => V I.val j z) (f := fun I : F => factor R r Z A I.val)
    (fun I => (Measurable.of_eval (hV I)).aemeasurable)
    (fun I => (measurable_factor R r Z A I).aestronglyMeasurable)
  let g := fun I z => factor R r Z A I fun j => V I j z
  have hs (z) : Real.exp (A * (charges V r Z R F z : ℝ)) = ∏ i : F, g i.val z :=
    (moment_eq r Z A R F z).trans (Finset.prod_coe_sort F (fun i => g i z)).symm
  simp_rw [hs]
  refine le_trans hx.le ?_
  refine le_trans (Finset.prod_coe_sort F (fun i => ∫ z, g i z ∂P)).le ?_
  apply le_trans _ (Real.exp_le_exp.mpr (sum_perBand R F))
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    (fun i _ => hb i)

/-- Exponential Markov for finitely many bands, then all bands. -/
lemma count_bound (hV : ∀ I j, Measurable (V I j)) (hi : iIndepFun (fun I z j => V I j z) P)
    {r Z A : ℝ} (hA : 0 ≤ A) {R : Finset ℕ}
    (hb : ∀ I, (∫ z, factor R r Z A I (fun j => V I j z) ∂P) ≤ Real.exp (perBand R I)) (ε : ℝ) :
    P.real {z | ε * (R.card : ℝ) <
      ((R.filter fun j => ∃ I, allowance r Z I j < V I j z).card : ℝ)} ≤
      Real.exp ((1-A*ε)*R.card) := by
  let S := fun F => {z | ε * (R.card : ℝ) < charges V r Z R F z}
  have hS : Monotone S := fun F H h z hz =>
    lt_of_lt_of_le hz ((Nat.cast_le (α := ℝ)).mpr (charges_mono r Z R z h))
  have hsub : {z | ε * (R.card : ℝ) <
      ((R.filter fun j => ∃ I, allowance r Z I j < V I j z).card : ℝ)} ⊆ ⋃ F, S F := by
    intro z hz
    obtain ⟨F,hF⟩ := count_charges (V := V) r Z R z
    exact mem_iUnion.mpr ⟨F,lt_of_lt_of_le hz ((Nat.cast_le (α := ℝ)).mpr hF)⟩
  have one (F) : P.real (S F) ≤ Real.exp ((1-A*ε)*R.card) := by
    let b := Real.exp (A*(ε*R.card))
    have ht := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
      fun _ => (Real.exp_pos _).le) (moment_integrable (P := P) hV hA R F (r := r) (Z := Z)) b
    have hs : S F ⊆ {z | b ≤ Real.exp (A * (charges V r Z R F z : ℝ))} :=
      fun _ hz => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hz) hA)
    apply (measureReal_mono hs).trans
    rw [show (1-A*ε)*R.card = R.card - A*(ε*R.card) by ring,Real.exp_sub,
      le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact ht.trans (moment_bound hV hi hb F)
  apply (measureReal_mono hsub).trans
  apply ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
  rw [hS.directed_le.measure_iUnion]
  exact iSup_le fun F => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (Real.exp_pos _).le).mpr (one F)

end BandCount

open BandCount in
/-- X08, M2, the count. The exponent A is chosen first, the allowance after it. -/
theorem bandCountSupply : BandCountSupply := by
  intro C c r d e ε J hC hc hr hd hde hε hJ
  let a := (e-d)/Real.log 2
  have ha : 0 < a := div_pos (by linarith) (Real.log_pos (by norm_num))
  let A := (1+J/a)/ε
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨Z₀,h₀,hb⟩ := factor_mean hC hc hr hA.le
  refine ⟨Z₀,Real.exp (J/a),h₀,Real.exp_pos _,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn Ω _ P _ V hV hi ht Z hZ
  refine (count_bound hV hi hA.le (hb Ω P V hV ht Z hZ (indices d e n)) ε).trans ?_
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hn),← Real.exp_add,Real.exp_le_exp,
    show 1 - A*ε = -(J/a) by unfold A; rw [div_mul_cancel₀ _ hε.ne'];ring]
  calc
    _ ≤ -(J/a)*(a*Real.log n - 1) :=
      mul_le_mul_of_nonpos_left (indices_size hd hde hn) (neg_nonpos.mpr (by positivity))
    _ = _ := by field_simp; ring

end TetrominoDeposition.Exchange
