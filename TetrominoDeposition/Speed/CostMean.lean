/-
Le Chen. The mean of the window cost is bounded uniformly in the window size: each of the four
products (ring count at an end site) × (growth bound of an outside bond) has a mean bounded by
a constant built from the rate, the depth parameter and the mean absolute gradients. (M4d′).
-/
module

public import TetrominoDeposition.Speed.ProfileMass
public import TetrominoDeposition.Speed.ClockSide
public import TetrominoDeposition.Cell.DepthClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ρ : Measure Pair} [IsProbabilityMeasure ρ]

/-- The depth at a site over (0,t] has a depth law with parameter 3t. -/
lemma depth_law (hc : Clocks P N) (t : Time) (y : ℤ) :
    DepthLaw P (fun ω => seek .output (N ω) {0} {-1,0,1} 0 t y) (3 * t) := by
  have h := (twoSearches.{u}.2 Ω P N hc).1 .output {0} {-1,0,1} 0 t bot_le y
  convert h using 2
  · simp
  · exact (sub_eq_self.mpr (NNReal.coe_eq_zero.mpr rfl)).symm

/-- The clock increment at a site. -/
def incr (N : Ω → Counts) (s t : Time) (a : ℤ) (ω : Ω) : ℕ := N ω a t - N ω a s

lemma incr_law (hc : Clocks P N) {s t : Time} (hst : s ≤ t) (a : ℤ) :
    HasLaw (incr N s t a) (poissonMeasure (t - s)) P :=
  hc.2.2.2.2 a s t hst

/-- The growth bound of one site of one profile, as a cost term. -/
def growthE (N : Ω → Counts) (t : Time) (c : Bool) (y : ℤ) (z : Pair × Ω) : ℝ≥0∞ :=
  2 * massAt c y (z.1, depthAt (N z.2) t y) + (depthAt (N z.2) t y : ℝ≥0∞)

/-- The bound of one outside bond, as a cost term. -/
def bondE (N : Ω → Counts) (t : Time) (i : ℤ) (z : Pair × Ω) : ℝ≥0∞ :=
  ENNReal.ofReal |grad (side true z.1) i| + ENNReal.ofReal |grad (side false z.1) i| +
    growthE N t true (i+1) z + growthE N t true i z +
    growthE N t false (i+1) z + growthE N t false i z

/-- The constant bounding E[K · depth]. -/
def depthConst (s t : Time) : ℝ≥0∞ :=
  ((t - s : Time) : ℝ≥0∞) * ((t - s : Time) + 1) +
    ENNReal.ofReal (2 * Real.exp (Real.exp 1 * (3 * (t : ℝ))))

lemma depth_aemeasurable (hc : Clocks P N) (t : Time) (y : ℤ) :
    AEMeasurable (fun ω => depthAt (N ω) t y) P :=
  (depth_law hc t y).2.1

lemma incr_measurable (hc : Clocks P N) (s t : Time) (a : ℤ) :
    Measurable (fun ω => (incr N s t a ω : ℝ≥0∞)) :=
  (measurable_of_countable _).comp
    (((measurable_pi_apply t).comp ((measurable_pi_apply a).comp hc.1)).sub
      ((measurable_pi_apply s).comp ((measurable_pi_apply a).comp hc.1)))

/-- A gradient term: the mean factorizes. -/
lemma grad_term (hc : Clocks P N) {s t : Time} (hst : s ≤ t) (a : ℤ) (hρ : JointlyStationary ρ)
    (c : Bool) (i : ℤ) :
    ∫⁻ z, (incr N s t a z.2 : ℝ≥0∞) * ENNReal.ofReal |grad (side c z.1) i| ∂(ρ.prod P) =
      bondMean ρ c * (t - s : Time) := by
  have hf : AEMeasurable (fun p : Pair => ENNReal.ofReal |grad (side c p) i|) ρ :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((grad_measurable i).comp (coord_measurable c)))).aemeasurable
  have e := lintegral_prod_mul (μ := ρ) (ν := P) hf (incr_measurable hc s t a).aemeasurable
  simp_rw [mul_comm (incr N s t a _ : ℝ≥0∞)]
  rw [e, bond_mean hρ c i, poisson_lintegral (incr_law hc hst a)]

/-- A growth term: at most (4 m + 1) times the depth constant. -/
lemma growth_term (hc : Clocks P N) {s t : Time} (hst : s ≤ t) (a : ℤ) (hρ : JointlyStationary ρ)
    (c : Bool) (y : ℤ) :
    ∫⁻ z, (incr N s t a z.2 : ℝ≥0∞) * growthE N t c y z ∂(ρ.prod P) ≤
      (4 * bondMean ρ c + 1) * depthConst s t := by
  set K : Ω → ℝ≥0∞ := fun ω => (incr N s t a ω : ℝ≥0∞)
  have hK : Measurable K := incr_measurable hc s t a
  have hDa := depth_aemeasurable hc t y
  set D' := hDa.mk _
  have hD' : Measurable D' := hDa.measurable_mk
  have hae : ∀ᵐ z ∂(ρ.prod P), depthAt (N z.2) t y = D' z.2 :=
    QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd hDa.ae_eq_mk
  have hKD : ∫⁻ ω, K ω * (depthAt (N ω) t y : ℝ≥0∞) ∂P ≤ depthConst s t :=
    count_depth_lintegral (incr_law hc hst a) (depth_law hc t y)
  have hKD' : ∫⁻ ω, K ω * (D' ω : ℝ≥0∞) ∂P ≤ depthConst s t := by
    refine le_trans (le_of_eq (lintegral_congr_ae (hDa.ae_eq_mk.mono fun ω h => ?_))) hKD
    dsimp only at h
    rw [h]
  -- split the growth term
  have hm1 : AEMeasurable (fun z : Pair × Ω => K z.2 * (2 * massAt c y (z.1, D' z.2)))
      (ρ.prod P) :=
    ((hK.comp measurable_snd).mul (measurable_const.mul ((massAt_measurable c y).comp
      (measurable_fst.prodMk (hD'.comp measurable_snd))))).aemeasurable
  calc ∫⁻ z, K z.2 * growthE N t c y z ∂(ρ.prod P)
      = ∫⁻ z, (K z.2 * (2 * massAt c y (z.1, D' z.2)) + K z.2 * (D' z.2 : ℝ≥0∞))
          ∂(ρ.prod P) := by
        refine lintegral_congr_ae (hae.mono fun z hz => ?_)
        simp only [growthE, hz, mul_add]
    _ = ∫⁻ z, K z.2 * (2 * massAt c y (z.1, D' z.2)) ∂(ρ.prod P) +
          ∫⁻ z, K z.2 * (D' z.2 : ℝ≥0∞) ∂(ρ.prod P) := lintegral_add_left' hm1 _
    _ ≤ (4 * bondMean ρ c) * depthConst s t + 1 * depthConst s t := by
        gcongr
        · have e := mass_mean_random (P := P) hρ c y hK hD'
          calc ∫⁻ z, K z.2 * (2 * massAt c y (z.1, D' z.2)) ∂(ρ.prod P)
              = 2 * ∫⁻ z, K z.2 * massAt c y (z.1, D' z.2) ∂(ρ.prod P) := by
                rw [← lintegral_const_mul' _ _ (by simp)]
                congr 1; funext z; ring
            _ = 2 * ∫⁻ ω, (2 * bondMean ρ c) * (K ω * (D' ω : ℝ≥0∞)) ∂P := by
                rw [e]; congr 1; refine lintegral_congr fun ω => ?_; ring
            _ = 2 * ((2 * bondMean ρ c) * ∫⁻ ω, K ω * (D' ω : ℝ≥0∞) ∂P) := by
                have hm : Measurable fun ω => K ω * (D' ω : ℝ≥0∞) :=
                  hK.mul ((measurable_of_countable _).comp hD')
                rw [lintegral_const_mul _ hm]
            _ ≤ (4 * bondMean ρ c) * depthConst s t := by
                rw [← mul_assoc, show (2:ℝ≥0∞) * (2 * bondMean ρ c) = 4 * bondMean ρ c by ring]
                gcongr
        · have hm : Measurable fun ω => K ω * (D' ω : ℝ≥0∞) :=
            hK.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp hD')
          have e := lintegral_prod_mul (μ := ρ) (ν := P) (f := fun _ => (1 : ℝ≥0∞))
            aemeasurable_const hm.aemeasurable
          simp only [one_mul, lintegral_const, measure_univ] at e
          rw [e, one_mul]
          exact hKD'
    _ = _ := by ring

/-- One ring count times one bond bound. -/
lemma pair_term (hc : Clocks P N) {s t : Time} (hst : s ≤ t) (a : ℤ) (hρ : JointlyStationary ρ)
    (i : ℤ) :
    ∫⁻ z, (incr N s t a z.2 : ℝ≥0∞) * bondE N t i z ∂(ρ.prod P) ≤
      (bondMean ρ true + bondMean ρ false) * (t - s : Time) +
        2 * ((4 * bondMean ρ true + 1) * depthConst s t) +
        2 * ((4 * bondMean ρ false + 1) * depthConst s t) := by
  set K : Ω → ℝ≥0∞ := fun ω => (incr N s t a ω : ℝ≥0∞)
  have hK : Measurable K := incr_measurable hc s t a
  have hg : ∀ c, AEMeasurable (fun z : Pair × Ω => K z.2 * ENNReal.ofReal |grad (side c z.1) i|)
      (ρ.prod P) := fun c =>
    ((hK.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((grad_measurable i).comp ((coord_measurable c).comp measurable_fst))))).aemeasurable
  have hgr : ∀ c y, AEMeasurable (fun z : Pair × Ω => K z.2 * growthE N t c y z) (ρ.prod P) := by
    intro c y
    have hDa := depth_aemeasurable hc t y
    have hD : AEMeasurable (fun z : Pair × Ω => depthAt (N z.2) t y) (ρ.prod P) :=
      hDa.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hmass : AEMeasurable (fun z : Pair × Ω => massAt c y (z.1, depthAt (N z.2) t y))
        (ρ.prod P) := (massAt_measurable c y).comp_aemeasurable (measurable_fst.aemeasurable.prodMk hD)
    exact (hK.comp measurable_snd).aemeasurable.mul ((aemeasurable_const.mul hmass).add
      ((measurable_of_countable _).comp_aemeasurable hD))
  have split : ∀ z, K z.2 * bondE N t i z =
      K z.2 * ENNReal.ofReal |grad (side true z.1) i| +
      K z.2 * ENNReal.ofReal |grad (side false z.1) i| +
      K z.2 * growthE N t true (i+1) z + K z.2 * growthE N t true i z +
      K z.2 * growthE N t false (i+1) z + K z.2 * growthE N t false i z := by
    intro z; unfold bondE; ring
  rw [lintegral_congr fun z => split z]
  have s1 : AEMeasurable (fun z : Pair × Ω => K z.2 * ENNReal.ofReal |grad (side true z.1) i| + K z.2 * ENNReal.ofReal |grad (side false z.1) i|) (ρ.prod P) :=
    (hg true).add (hg false)
  have s2 : AEMeasurable (fun z : Pair × Ω => K z.2 * ENNReal.ofReal |grad (side true z.1) i| + K z.2 * ENNReal.ofReal |grad (side false z.1) i| + K z.2 * growthE N t true (i+1) z) (ρ.prod P) :=
    s1.add (hgr true (i+1))
  have s3 : AEMeasurable (fun z : Pair × Ω => K z.2 * ENNReal.ofReal |grad (side true z.1) i| + K z.2 * ENNReal.ofReal |grad (side false z.1) i| + K z.2 * growthE N t true (i+1) z +
      K z.2 * growthE N t true i z) (ρ.prod P) := s2.add (hgr true i)
  have s4 : AEMeasurable (fun z : Pair × Ω => K z.2 * ENNReal.ofReal |grad (side true z.1) i| + K z.2 * ENNReal.ofReal |grad (side false z.1) i| + K z.2 * growthE N t true (i+1) z +
      K z.2 * growthE N t true i z + K z.2 * growthE N t false (i+1) z) (ρ.prod P) := s3.add (hgr false (i+1))
  rw [lintegral_add_left' s4, lintegral_add_left' s3, lintegral_add_left' s2,
    lintegral_add_left' s1, lintegral_add_left' (hg true)]
  rw [grad_term hc hst a hρ true i, grad_term hc hst a hρ false i]
  have g1 := growth_term hc hst a hρ true (i+1)
  have g2 := growth_term hc hst a hρ true i
  have g3 := growth_term hc hst a hρ false (i+1)
  have g4 := growth_term hc hst a hρ false i
  calc bondMean ρ true * ((t - s : Time) : ℝ≥0∞) + bondMean ρ false * ((t - s : Time) : ℝ≥0∞) +
        ∫⁻ z, K z.2 * growthE N t true (i+1) z ∂(ρ.prod P) +
        ∫⁻ z, K z.2 * growthE N t true i z ∂(ρ.prod P) +
        ∫⁻ z, K z.2 * growthE N t false (i+1) z ∂(ρ.prod P) +
        ∫⁻ z, K z.2 * growthE N t false i z ∂(ρ.prod P)
      ≤ bondMean ρ true * ((t - s : Time) : ℝ≥0∞) + bondMean ρ false * ((t - s : Time) : ℝ≥0∞) +
        (4 * bondMean ρ true + 1) * depthConst s t + (4 * bondMean ρ true + 1) * depthConst s t +
        (4 * bondMean ρ false + 1) * depthConst s t +
        (4 * bondMean ρ false + 1) * depthConst s t := by gcongr
    _ = _ := by ring

omit [IsProbabilityMeasure ρ] in
lemma growthE_aemeasurable (hc : Clocks P N) (t : Time) (c : Bool) (y : ℤ) :
    AEMeasurable (growthE N t c y) (ρ.prod P) := by
  have hD : AEMeasurable (fun z : Pair × Ω => depthAt (N z.2) t y) (ρ.prod P) :=
    (depth_aemeasurable hc t y).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hmass : AEMeasurable (fun z : Pair × Ω => massAt c y (z.1, depthAt (N z.2) t y))
      (ρ.prod P) := (massAt_measurable c y).comp_aemeasurable (measurable_fst.aemeasurable.prodMk hD)
  exact (aemeasurable_const.mul hmass).add ((measurable_of_countable _).comp_aemeasurable hD)

omit [IsProbabilityMeasure ρ] in
lemma bondE_aemeasurable (hc : Clocks P N) (t : Time) (i : ℤ) :
    AEMeasurable (bondE N t i) (ρ.prod P) := by
  have hg : ∀ c, AEMeasurable (fun z : Pair × Ω => ENNReal.ofReal |grad (side c z.1) i|)
      (ρ.prod P) := fun c =>
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((grad_measurable i).comp ((coord_measurable c).comp measurable_fst)))).aemeasurable
  exact (((((hg true).add (hg false)).add (growthE_aemeasurable hc t true (i+1))).add
    (growthE_aemeasurable hc t true i)).add (growthE_aemeasurable hc t false (i+1))).add
    (growthE_aemeasurable hc t false i)

/-- The constant bounding one ring count times one bond bound. -/
def pairConst (ρ : Measure Pair) (s t : Time) : ℝ≥0∞ :=
  (bondMean ρ true + bondMean ρ false) * (t - s : Time) +
    2 * ((4 * bondMean ρ true + 1) * depthConst s t) +
    2 * ((4 * bondMean ρ false + 1) * depthConst s t)

/-- The window cost: ring counts at the two end sites times the bounds of the
two outside bonds. -/
def costE (N : Ω → Counts) (s t : Time) (L : ℕ) (z : Pair × Ω) : ℝ≥0∞ :=
  ((incr N s t (-(L:ℤ)) z.2 : ℝ≥0∞) + incr N s t L z.2) *
    (bondE N t (-(L:ℤ)-1) z + bondE N t L z)

/-- The mean window cost is bounded uniformly in the window size. -/
theorem cost_mean (hc : Clocks P N) {s t : Time} (hst : s ≤ t) (hρ : JointlyStationary ρ)
    (L : ℕ) : ∫⁻ z, costE N s t L z ∂(ρ.prod P) ≤ 4 * pairConst ρ s t := by
  set K1 : Ω → ℝ≥0∞ := fun ω => (incr N s t (-(L:ℤ)) ω : ℝ≥0∞)
  set K2 : Ω → ℝ≥0∞ := fun ω => (incr N s t L ω : ℝ≥0∞)
  have hK1 : AEMeasurable (fun z : Pair × Ω => K1 z.2) (ρ.prod P) :=
    ((incr_measurable hc s t _).comp measurable_snd).aemeasurable
  have hK2 : AEMeasurable (fun z : Pair × Ω => K2 z.2) (ρ.prod P) :=
    ((incr_measurable hc s t _).comp measurable_snd).aemeasurable
  have hb1 := bondE_aemeasurable (ρ := ρ) hc t (-(L:ℤ)-1)
  have hb2 := bondE_aemeasurable (ρ := ρ) hc t (L:ℤ)
  have e : ∀ z, costE N s t L z = K1 z.2 * bondE N t (-(L:ℤ)-1) z + K1 z.2 * bondE N t L z +
      K2 z.2 * bondE N t (-(L:ℤ)-1) z + K2 z.2 * bondE N t L z := by
    intro z; unfold costE; ring
  have s1 : AEMeasurable (fun z : Pair × Ω => K1 z.2 * bondE N t (-(L:ℤ)-1) z) (ρ.prod P) :=
    hK1.mul hb1
  have s2 : AEMeasurable (fun z : Pair × Ω => K1 z.2 * bondE N t (-(L:ℤ)-1) z +
      K1 z.2 * bondE N t L z) (ρ.prod P) := s1.add (hK1.mul hb2)
  have s3 : AEMeasurable (fun z : Pair × Ω => K1 z.2 * bondE N t (-(L:ℤ)-1) z +
      K1 z.2 * bondE N t L z + K2 z.2 * bondE N t (-(L:ℤ)-1) z) (ρ.prod P) :=
    s2.add (hK2.mul hb1)
  rw [lintegral_congr e, lintegral_add_left' s3, lintegral_add_left' s2, lintegral_add_left' s1]
  have p1 := pair_term (ρ := ρ) hc hst (-(L:ℤ)) hρ (-(L:ℤ)-1)
  have p2 := pair_term (ρ := ρ) hc hst (-(L:ℤ)) hρ (L:ℤ)
  have p3 := pair_term (ρ := ρ) hc hst (L:ℤ) hρ (-(L:ℤ)-1)
  have p4 := pair_term (ρ := ρ) hc hst (L:ℤ) hρ (L:ℤ)
  rw [show (4 : ℝ≥0∞) * pairConst ρ s t = pairConst ρ s t + pairConst ρ s t +
    pairConst ρ s t + pairConst ρ s t by ring]
  exact add_le_add (add_le_add (add_le_add p1 p2) p3) p4

end TetrominoDeposition.Speed
