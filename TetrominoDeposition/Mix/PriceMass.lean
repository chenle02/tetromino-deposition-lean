/-
Le Chen. L:mix-n-g02: the mass of a price set, E:mix-n-g02-4.
An independent integer difference with small atoms compares the chance of hitting a set of
prices with the sum of the chances of coming within one unit of each. No assumption on the
set. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PoissonAtom
public import TetrominoDeposition.Ring.PoissonMoments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}

/-- The comparison for a fixed shift r. -/
lemma fixed_mass {ν : Measure ℤ} [IsProbabilityMeasure ν] {A δ : ℝ≥0∞} {d : ℝ}
    (atom : ∀ a, ν {a} ≤ A) (tail : ν {z : ℤ | 1/2 < |d * z|} ≤ δ) (hδ : δ ≤ 1/2)
    (S : Set ℤ) (r : ℤ) : ν {z | r + z ∈ S} ≤
      δ + 2 * A * ∑' a : S, ν {z : ℤ | |d * (((r + z : ℤ) : ℝ) - (a : ℤ))| ≤ 1} := by
  have half : 1/2 ≤ ν {z : ℤ | |d * z| ≤ 1/2} := by
    have h1 : ({z : ℤ | 1/2 < |d * z|} : Set ℤ)ᶜ = {z : ℤ | |d * z| ≤ 1/2} := by
      ext z; simp
    rw [← h1, prob_compl_eq_one_sub .of_discrete]
    refine le_trans ?_ (tsub_le_tsub_left (tail.trans hδ) 1)
    rw [one_div, ENNReal.one_sub_inv_two]
  have cover : {z | r + z ∈ S} ⊆ {z : ℤ | 1/2 < |d * z|} ∪
      ⋃ a : S, ({z : ℤ | z = a - r} ∩ {z : ℤ | |d * z| ≤ 1/2}) := by
    intro z hz
    rcases lt_or_ge (1/2) |d * z| with h | h
    · exact .inl h
    · exact .inr (mem_iUnion.mpr ⟨⟨r+z,hz⟩,by change z = r + z - r; ring,h⟩)
  refine (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add tail ?_))
  refine (measure_iUnion_le _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  by_cases h : |d * (((a : ℤ) - r : ℤ) : ℝ)| ≤ 1/2
  · have near : {z : ℤ | |d * z| ≤ 1/2} ⊆
        {z : ℤ | |d * (((r + z : ℤ) : ℝ) - (a : ℤ))| ≤ 1} := by
      intro z hz
      have e : d * (((r + z : ℤ) : ℝ) - (a : ℤ)) = d * z - d * (((a : ℤ) - r : ℤ) : ℝ) := by
        push_cast; ring
      change |_| ≤ 1
      rw [e]
      have hz' : |d * z| ≤ 1/2 := hz
      exact (abs_sub _ _).trans (by linarith)
    calc _ ≤ ν {(a : ℤ) - r} := measure_mono inter_subset_left
      _ ≤ A := atom _
      _ = 2 * A * (1/2) := by
        rw [mul_comm 2 A, mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
          mul_one]
      _ ≤ _ := by gcongr; exact half.trans (measure_mono near)
  · have : ({z : ℤ | z = a - r} ∩ {z : ℤ | |d * z| ≤ 1/2}) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact h
    rw [this, measure_empty]
    exact zero_le

/-- E:mix-n-g02-4 on an event C decided by V, for X/d = R(V) + D with D independent of V. -/
theorem price_mass [IsProbabilityMeasure P] {V : Ω → E} {D : Ω → ℤ} (hV : Measurable V)
    (hD : Measurable D) (ind : IndepFun V D P) {A δ : ℝ≥0∞} {d : ℝ}
    (atom : ∀ a, P {ω | D ω = a} ≤ A) (tail : P {ω | 1/2 < |d * D ω|} ≤ δ) (hδ : δ ≤ 1/2)
    {C : Set E} (hC : MeasurableSet C) {R : E → ℤ} (hR : Measurable R) (S : Set ℤ) :
    P {ω | V ω ∈ C ∧ R (V ω) + D ω ∈ S} ≤ δ + 2 * A *
      ∑' a : S, P {ω | V ω ∈ C ∧ |d * (((R (V ω) + D ω : ℤ) : ℝ) - (a : ℤ))| ≤ 1} := by
  have : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have split (T : Set ℤ) : MeasurableSet {q : E × ℤ | q.1 ∈ C ∧ R q.1 + q.2 ∈ T} ∧
      P {ω | V ω ∈ C ∧ R (V ω) + D ω ∈ T} =
        ∫⁻ v, C.indicator (fun v => P.map D {z | R v + z ∈ T}) v ∂P.map V := by
    have hm : MeasurableSet {q : E × ℤ | q.1 ∈ C ∧ R q.1 + q.2 ∈ T} :=
      (measurable_fst hC).inter (((hR.comp measurable_fst).add measurable_snd) .of_discrete)
    refine ⟨hm,?_⟩
    have h1 : P {ω | V ω ∈ C ∧ R (V ω) + D ω ∈ T} =
        P.map (fun ω => (V ω,D ω)) {q : E × ℤ | q.1 ∈ C ∧ R q.1 + q.2 ∈ T} :=
      (Measure.map_apply (hV.prodMk hD) hm).symm
    rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hD.aemeasurable).mp ind,
      Measure.prod_apply hm]
    refine lintegral_congr fun v => ?_
    by_cases hv : v ∈ C
    · rw [indicator_of_mem hv]; congr 1; ext z; simp [hv]
    · rw [indicator_of_notMem hv]
      convert measure_empty (μ := P.map D)
      ext z; simp [hv]
  have meas (T : Set ℤ) :
      Measurable (C.indicator fun v => P.map D {z | R v + z ∈ T}) := by
    refine Measurable.indicator ?_ hC
    exact measurable_measure_prodMk_left (ν := P.map D) (s := {q : E × ℤ | R q.1 + q.2 ∈ T})
      (((hR.comp measurable_fst).add measurable_snd) .of_discrete)
  let G : ℤ → Set ℤ := fun a => {z : ℤ | |d * ((z : ℝ) - a)| ≤ 1}
  have near : (∑' a : S, P {ω | V ω ∈ C ∧ |d * (((R (V ω) + D ω : ℤ) : ℝ) - (a : ℤ))| ≤ 1}) =
      ∫⁻ v, ∑' a : S, C.indicator (fun v => P.map D {z | R v + z ∈ G a}) v ∂P.map V := by
    rw [lintegral_tsum fun a : S => (meas (G a)).aemeasurable]
    exact tsum_congr fun a => (split (G a)).2
  rw [(split S).2, near,
    ← lintegral_const_mul _ (Measurable.tsum fun a : S => meas (G a))]
  calc _ ≤ ∫⁻ v, (δ + 2 * A * ∑' a : S, C.indicator (fun v => P.map D
        {z | R v + z ∈ G a}) v) ∂P.map V := by
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ C
        · simp only [indicator_of_mem hv]
          refine fixed_mass (fun a => ?_) ?_ hδ S (R v)
          · rw [Measure.map_apply hD .of_discrete]; exact atom a
          · rw [Measure.map_apply hD .of_discrete]; exact tail
        · rw [indicator_of_notMem hv]; exact zero_le
    _ = _ := by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

section Difference

variable [IsProbabilityMeasure P] {M N : Ω → ℕ} {x : ℝ≥0}

/-- Atoms of the difference of two independent counts. -/
lemma difference_atom {A : ℝ≥0∞} (hM : Measurable M) (hN : Measurable N) (ind : IndepFun M N P)
    (atom : ∀ n, P {ω | M ω = n} ≤ A) (a : ℤ) : P {ω | (M ω : ℤ) - N ω = a} ≤ A := by
  have : IsProbabilityMeasure (P.map N) :=
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).mpr inferInstance
  have hm : MeasurableSet {q : ℕ × ℕ | (q.2 : ℤ) - q.1 = a} := .of_discrete
  have h1 : P {ω | (M ω : ℤ) - N ω = a} =
      P.map (fun ω => (N ω,M ω)) {q : ℕ × ℕ | (q.2 : ℤ) - q.1 = a} :=
    (Measure.map_apply (hN.prodMk hM) hm).symm
  rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hN.aemeasurable hM.aemeasurable).mp ind.symm,
    Measure.prod_apply hm]
  calc _ ≤ ∫⁻ _, A ∂P.map N := by
        refine lintegral_mono fun n => ?_
        rw [Measure.map_apply hM .of_discrete]
        refine le_trans (measure_mono fun ω hω => ?_) (atom (a + n).toNat)
        change (M ω : ℤ) - n = a at hω
        change M ω = _
        omega
    _ = A := by rw [lintegral_const, measure_univ, mul_one]

/-- Chebyshev for the difference in units of d, with variance 2d²x. -/
lemma difference_tail (hM : Measurable M) (hN : Measurable N) (ind : IndepFun M N P)
    (lM : HasLaw M (poissonMeasure x) P) (lN : HasLaw N (poissonMeasure x) P) (d : ℝ) :
    P {ω | 1/2 < |d * (((M ω : ℤ) - N ω : ℤ) : ℝ)|} ≤ ENNReal.ofReal (8 * (d^2 * x)) := by
  have cM : Measurable fun ω => (M ω : ℝ) := (measurable_of_countable Nat.cast).comp hM
  have cN : Measurable fun ω => (N ω : ℝ) := (measurable_of_countable Nat.cast).comp hN
  have mM := Ring.poisson_memLp hM lM
  have mN := Ring.poisson_memLp hN lN
  have h := meas_ge_le_variance_div_sq ((mM.sub mN).const_mul d) (c := 1/2) (by norm_num)
  have i : IndepFun (fun ω => (M ω : ℝ)) (fun ω => (N ω : ℝ)) P :=
    ind.comp (measurable_of_countable Nat.cast) (measurable_of_countable Nat.cast)
  have v : variance (fun ω => d * ((fun ω => (M ω : ℝ)) - fun ω => (N ω : ℝ)) ω) P =
      2 * (d^2 * x) := by
    rw [variance_const_mul, variance_sub mM mN, i.covariance_eq_zero mM mN,
      Ring.poisson_variance hM lM,
      Ring.poisson_variance hN lN]
    ring
  have e : (∫ ω, d * ((fun ω => (M ω : ℝ)) - fun ω => (N ω : ℝ)) ω ∂P) = 0 := by
    rw [integral_const_mul]
    simp only [Pi.sub_apply]
    rw [integral_sub (mM.integrable one_le_two) (mN.integrable one_le_two),
      Ring.poisson_mean hM lM, Ring.poisson_mean hN lN, sub_self, mul_zero]
  rw [v, e] at h
  refine (measure_mono fun ω hω => ?_).trans (h.trans_eq (congrArg _ (by ring)))
  change 1/2 ≤ |_ - 0|
  have hω' : 1/2 < |d * (((M ω : ℤ) - N ω : ℤ) : ℝ)| := hω
  push_cast at hω'
  rw [sub_zero]
  exact hω'.le

/-- Step 1 for two independent S counts of the sticky time v ≤ 1/16 at the fraction a, with the
constant of the book: A = (2e/√v)√a and d = √a. -/
theorem count_mass {V : Ω → E} (hV : Measurable V) (hM : Measurable M) (hN : Measurable N)
    (ind : IndepFun M N P) (iV : IndepFun V (fun ω => (M ω,N ω)) P)
    (lM : HasLaw M (poissonMeasure x) P) (lN : HasLaw N (poissonMeasure x) P) {a v : ℝ}
    (ha : 0 < a) (hv : 0 < v) (hv1 : v ≤ 1/16) (hx : (x : ℝ) = v * ((1 - a) / a))
    {C : Set E} (hC : MeasurableSet C) {R : E → ℤ} (hR : Measurable R) (S : Set ℤ) :
    P {ω | V ω ∈ C ∧ R (V ω) + ((M ω : ℤ) - N ω) ∈ S} ≤ ENNReal.ofReal (8 * v) +
      2 * ENNReal.ofReal (2 * Real.exp 1 / √v * √a) * ∑' p : S, P {ω | V ω ∈ C ∧
        |√a * (((R (V ω) + ((M ω : ℤ) - N ω) : ℤ) : ℝ) - (p : ℤ))| ≤ 1} := by
  have e : √a ^ 2 * x = v * (1 - a) := by rw [Real.sq_sqrt ha.le, hx]; field_simp
  have hD : Measurable fun ω => (M ω : ℤ) - N ω :=
    (measurable_of_countable fun q : ℕ × ℕ => (q.1 : ℤ) - q.2).comp (hM.prodMk hN)
  have iD : IndepFun V (fun ω => (M ω : ℤ) - N ω) P :=
    iV.comp measurable_id (measurable_of_countable fun q : ℕ × ℕ => (q.1 : ℤ) - q.2)
  refine price_mass hV hD iD (difference_atom hM hN ind fun n => ?_) ?_ ?_ hC hR S
  · have h1 : P {ω | M ω = n} = poissonMeasure x {n} := by
      rw [← lM.map_eq, Measure.map_apply hM .of_discrete]; rfl
    rw [h1, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (sticky_atom ha hv (by linarith) hx n)
  · refine (difference_tail hM hN ind lM lN (√a)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [e]
    nlinarith
  · rw [show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end Difference

end TetrominoDeposition.Mix
