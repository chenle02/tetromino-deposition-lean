/-
Le Chen. T:line-variance (c), E:jar-rate. Charge a rejected eligible candidate to the at
most six sites near it that descend from zero. The rejected clocks are independent of the kept
history. Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.Stopped.Decisions
public import TetrominoDeposition.Cell.ClockCost

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention Ancestry

variable {X : JarHistory} {T v : Time} {i : ℤ}

/-- A measurable version of the ancestor just before a time up to T. -/
def jarOrigin (T : Time) (z : JarHistory × Time × ℤ) : ℤ :=
  ((parentReaders T false).choose z).2

lemma jarOrigin_meas (T : Time) : Measurable (jarOrigin T) := by
  let _ : MeasurableSpace (List (Key × ℤ) × ℤ) := ⊤
  have hm : Measurable (parentReaders T false).choose :=
    measurable_to_countable' (parentReaders T false).choose_spec.1
  exact (show Measurable (Prod.snd : List (Key × ℤ) × ℤ → ℤ) from fun _ _ => trivial).comp hm

lemma jarOrigin_eq (hX : good X.1) (hv : v ≤ T) (y : ℤ) :
    jarOrigin T (X, v, y) = jarAncestor X.1 X.2 false v y :=
  congrArg Prod.snd ((parentReaders T false).choose_spec.2 X.1 hX X.2 v hv y)

def jarLabel (T : Time) (X : JarHistory) (v : Time) (y : ℤ) : ℝ≥0∞ :=
  if jarOrigin T (X, v, y) = 0 then 1 else 0

/-- The number of sites at offsets from -1 to 4 that descend from zero. -/
def jarNear (T : Time) (X : JarHistory) (v : Time) (a : ℤ) : ℝ≥0∞ :=
  ∑ c ∈ Finset.Icc (-1 : ℤ) 4, jarLabel T X v (a + c)

lemma jarNear_meas (T : Time) (a : ℤ) :
    Measurable fun z : JarHistory × Time => jarNear T z.1 z.2 a := by
  refine Finset.measurable_fun_sum _ fun c _ => ?_
  exact Measurable.ite (measurableSet_eq_fun ((jarOrigin_meas T).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))) measurable_const)
    measurable_const measurable_const

lemma jarEligible_near (hX : good X.1) (hv : v ≤ T) {g : Mark}
    (he : jarEligible X v i g = true) : 1 ≤ jarNear T X v i := by
  have h0 : jarAncestor X.1 X.2 false v (jarInput X v i g) = 0 := of_decide_eq_true he
  have hl : jarLabel T X v (i + (jarInput X v i g - i)) = 1 := by
    rw [add_sub_cancel, jarLabel, jarOrigin_eq hX hv, h0, ite_eq_left rfl]
  rw [← hl]
  exact Finset.single_le_sum (f := fun c => jarLabel T X v (i + c)) (fun _ _ => zero_le)
    (jarInput_near X v i g)

lemma jarNear_total (T : Time) (X : JarHistory) (v : Time) :
    (∑' a, jarNear T X v a) = 6 * ∑' a, jarLabel T X v a := by
  have h (c : ℤ) : (∑' a, jarLabel T X v (a + c)) = ∑' a, jarLabel T X v a :=
    (Equiv.addRight c).tsum_eq _
  simp only [jarNear]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  simp only [h, Finset.sum_const, nsmul_eq_mul]
  norm_num

/-- One rejected candidate with index k, read from the rejected clock q of its anchor. -/
def jarEntry (T : Time) (a : ℤ) (k : ℕ) (z : JarHistory × ClockRow) : ℝ≥0∞ :=
  if k ∈ Finset.Ico (z.2 0) (z.2 T) then
    jarNear T z.1 (arrival (fun _ => z.2) 0 T k) a
  else 0

lemma jarEntry_meas (T : Time) (a : ℤ) (k : ℕ) : Measurable (jarEntry T a k) := by
  refine Measurable.ite ?_ ((jarNear_meas T a).comp
    (measurable_fst.prodMk ((row_arrival_meas T k).comp measurable_snd))) measurable_const
  simp only [Finset.mem_Ico, ofPred_and]
  exact (measurableSet_le measurable_snd.eval measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd.eval)

def jarRowBill (T : Time) (a : ℤ) (z : JarHistory × ClockRow) : ℝ≥0∞ :=
  ∑' k, jarEntry T a k z

lemma jarRowBill_meas (T : Time) (a : ℤ) : Measurable (jarRowBill T a) :=
  Measurable.tsum (jarEntry_meas T a)

/-- The whole bill of the kept history Z.1 and the rejected history Z.2. -/
def jarBill (T : Time) (Z : JarHistory × JarHistory) : ℝ≥0∞ :=
  ∑' z : Slot, jarEntry T z.1 z.2 (Z.1, Z.2.1 z.1)

lemma jarBill_meas (T : Time) : Measurable (jarBill T) :=
  Measurable.tsum fun z => (jarEntry_meas T z.1 z.2).comp
    (measurable_fst.prodMk (measurable_snd.fst.eval))

variable {μ : Measure Mark} [IsProbabilityMeasure μ] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks}

lemma jarLabel_mass (h : Inputs μ P N B) (hv : v ≤ T) :
    (∫⁻ ω, ∑' a, jarLabel T (N ω, B ω) v a ∂P) = 1 := by
  obtain ⟨_, he, hr, hs⟩ := ((jarAncestry.2.2.2 μ Ω P N B h).2 v false).2.1
    (fun _ => 1) measurable_const
  have hm : (∫⁻ ω, jarIncoming false v (fun _ => 1) (N ω, B ω) ∂P) = 1 := by
    rw [he, tsum_congr hr, hs]
    simp
  rw [← hm]
  refine lintegral_congr_ae ?_
  filter_upwards [(depth_and_good h.1).2] with ω hn
  refine tsum_congr fun a => ?_
  simp only [jarLabel, jarOrigin_eq (X := (N ω, B ω)) hn hv, indicator, jarDescendants,
    mem_ofPred_eq]
  congr

lemma jarNear_mass (h : Inputs μ P N B) (hv : v ≤ T) :
    (∫⁻ ω, ∑' a, jarNear T (N ω, B ω) v a ∂P) = 6 := by
  simp_rw [jarNear_total]
  rw [lintegral_const_mul' _ _ (by norm_num), jarLabel_mass h hv, mul_one]

lemma jarCommon_row (h : Inputs μ P N B) (T : Time) (q : ClockRow) :
    (∫⁻ ω, ∑' a, jarRowBill T a ((N ω, B ω), q) ∂P) = 6 * ((q T - q 0 : ℕ) : ℝ≥0∞) := by
  let f (k : ℕ) (ω : Ω) := ∑' a, jarEntry T a k ((N ω, B ω), q)
  have mf (k : ℕ) : Measurable (f k) :=
    Measurable.tsum fun a => (jarEntry_meas T a k).comp
      ((h.1.1.prodMk h.2.1).prodMk measurable_const)
  have he (ω : Ω) : (∑' a, jarRowBill T a ((N ω, B ω), q)) = ∑' k, f k ω := tsum_comm
  simp_rw [he]
  rw [lintegral_tsum fun k => (mf k).aemeasurable]
  have ht (k : ℕ) : (∫⁻ ω, f k ω ∂P) = if k ∈ Finset.Ico (q 0) (q T) then 6 else 0 := by
    by_cases hk : k ∈ Finset.Ico (q 0) (q T)
    · simp only [f, jarEntry, hk, ↓reduceIte]
      exact jarNear_mass h (arrival_horizon _ _ _ _)
    · simp only [f, jarEntry, hk, ↓reduceIte, tsum_zero, lintegral_zero]
  simp_rw [ht]
  rw [tsum_eq_sum (s := Finset.Ico (q 0) (q T)) (fun k hk => ite_eq_right hk),
    Finset.sum_congr rfl (fun k hk => ite_eq_left hk)]
  simp [mul_comm]

omit [IsProbabilityMeasure P] in
lemma jarCount_mean (h : Clocks P N) (T : Time) :
    (∫⁻ ω, ((N ω 0 T - N ω 0 0 : ℕ) : ℝ≥0∞) ∂P) = T := by
  have hl := h.2.2.2.2 0 0 T bot_le
  have he := size_shift (T - 0) (fun _ => 1)
  simp only [mul_one, lintegral_const, measure_univ] at he
  have hf := lintegral_map' (measurable_of_countable
    (Nat.cast : ℕ → ℝ≥0∞)).aemeasurable hl.aemeasurable
  rw [hl.map_eq, he] at hf
  simpa using hf.symm

/-- Every rejected clock may be replaced by the one at zero, after the sum over the anchors. -/
lemma jarBill_mean (h : Inputs μ P N B) (T : Time) :
    (∫⁻ z : Ω × Ω, jarBill T ((N z.1, B z.1), (N z.2, B z.2)) ∂P.prod P) = 6 * (T : ℝ≥0∞) := by
  have mX : Measurable fun ω => (N ω, B ω) := h.1.1.prodMk h.2.1
  have mg (j : ℤ) : Measurable fun z : Ω × Ω => ((N z.1, B z.1), N z.2 j) :=
    (mX.comp measurable_fst).prodMk
      ((show Measurable (fun ω => N ω j) from h.1.1.eval).comp measurable_snd)
  have mf (a j : ℤ) : Measurable fun z : Ω × Ω => jarRowBill T a ((N z.1, B z.1), N z.2 j) :=
    (jarRowBill_meas T a).comp (mg j)
  have hrow (a : ℤ) : (∫⁻ z : Ω × Ω, jarRowBill T a ((N z.1, B z.1), N z.2 a) ∂P.prod P) =
      ∫⁻ z : Ω × Ω, jarRowBill T a ((N z.1, B z.1), N z.2 0) ∂P.prod P := by
    have he (j : ℤ) : (P.prod P).map (fun z : Ω × Ω => ((N z.1, B z.1), N z.2 j)) =
        (P.map fun ω => (N ω, B ω)).prod (P.map fun ω => N ω j) :=
      (Measure.map_prod_map P P mX h.1.1.eval).symm
    have hd : IdentDistrib (fun z : Ω × Ω => ((N z.1, B z.1), N z.2 a))
        (fun z : Ω × Ω => ((N z.1, B z.1), N z.2 0)) (P.prod P) (P.prod P) := by
      refine ⟨(mg a).aemeasurable, (mg 0).aemeasurable, ?_⟩
      rw [he, he, site_law h.1 h.1 a 0]
    exact (hd.comp (jarRowBill_meas T a)).lintegral_eq
  have hs (z : Ω × Ω) : jarBill T ((N z.1, B z.1), (N z.2, B z.2)) =
      ∑' a, jarRowBill T a ((N z.1, B z.1), N z.2 a) :=
    tsum_prod' (f := fun p : Slot => jarEntry T p.1 p.2 ((N z.1, B z.1), N z.2 p.1))
  simp_rw [hs]
  rw [lintegral_tsum fun a => (mf a a).aemeasurable, tsum_congr hrow,
    ← lintegral_tsum fun a => (mf a 0).aemeasurable,
    lintegral_prod_symm' _ (Measurable.tsum fun a => mf a 0)]
  change (∫⁻ w, ∫⁻ ω, ∑' a, jarRowBill T a ((N ω, B ω), N w 0) ∂P ∂P) = _
  simp_rw [jarCommon_row h]
  rw [lintegral_const_mul' _ _ (by norm_num), jarCount_mean h.1]

end TetrominoDeposition.EveryJar
