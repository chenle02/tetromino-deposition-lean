/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). The common clocks cannot increase the mean
absolute gradient difference. Port of Speed/EvolvedStationary and Speed/FlowContraction at
move reward one. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Equilibrium.Growth
public import TetrominoDeposition.Sh.AnchorEquilibriumTarget
public import TetrominoDeposition.Speed.FlowContraction

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Cell Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ρ : Measure Pair} [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure P] in
lemma full_inputs [IsProbabilityMeasure P] (hc : Clocks P N) :
    Inputs (Measure.dirac (cell true)) P N (fun _ => marks full) :=
  ⟨hc, measurable_const, indepFun_const_right _ _, iIndepFun_iff_measure_inter_preimage_eq_mul.2
    fun S A _ => by
      classical
      by_cases h : ∀ i ∈ S, cell true ∈ A i
      · have e1 : (⋂ i ∈ S, (fun _ : Ω => marks full i) ⁻¹' A i) = univ :=
          eq_univ_of_forall fun _ => mem_iInter₂.2 h
        rw [e1, measure_univ]
        refine (Finset.prod_eq_one fun i hi => ?_).symm
        rw [show (fun _ : Ω => marks full i) ⁻¹' A i = univ from
          eq_univ_of_forall fun _ => h i hi, measure_univ]
      · push Not at h
        obtain ⟨i, hi, hA⟩ := h
        have e0 : (fun _ : Ω => marks full i) ⁻¹' A i = ∅ :=
          eq_empty_of_forall_notMem fun _ => hA
        rw [Finset.prod_eq_zero hi (by rw [e0, measure_empty])]
        exact measure_mono_null (iInter₂_subset i hi) (by rw [e0, measure_empty]),
    fun _ => ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]; rfl⟩⟩

/-- The bond difference of the two flows at bond i and time r. -/
def evolvedBond (N : Ω → Counts) (r : Time) (i : ℤ) (z : Pair × Ω) : ℝ :=
  bondDiff (flowOf (N z.2) z.1.1 r) (flowOf (N z.2) z.1.2 r) i

/-- The shifted field and inputs. -/
def shiftedInput (N : Ω → Counts) (i : ℤ) (z : Pair × Ω) :
    (ℤ → ℝ × ℝ) × (Counts × Marks) :=
  (shift i (gradPair z.1), (shift i (N z.2), shiftMarks i (marks full)))

omit [IsProbabilityMeasure ρ] in
/-- The law of the shifted field and inputs does not depend on the shift. -/
lemma shifted_law (hc : Clocks P N) (hρ : JointlyStationary ρ) (i : ℤ) :
    (ρ.prod P).map (shiftedInput N i) = (ρ.prod P).map (shiftedInput N 0) := by
  have hin := full_inputs hc
  have law : ∀ d : ℤ, (ρ.prod P).map (shiftedInput N d) =
      (ρ.map gradPair).prod (P.map fun ω => (N ω, marks full)) := by
    intro d
    have hs : Measurable (fun p : Pair => shift d (gradPair p)) :=
      Measurable.of_eval fun x => (measurable_pi_apply (x+d)).comp gradPair_measurable
    have hi := catalogue_input_shift hin d
    have e : shiftedInput N d = Prod.map (fun p : Pair => shift d (gradPair p))
        (fun ω => (shift d (N ω), shiftMarks d (marks full))) := rfl
    rw [e, ← Measure.map_prod_map_of_aemeasurable _ _ hs.aemeasurable hi.aemeasurable_fst,
      (hρ.1 d).map_eq, hi.map_eq]
  rw [law i, law 0]

omit [IsProbabilityMeasure ρ] in
lemma shiftedInput_measurable (hc : Clocks P N) (i : ℤ) :
    AEMeasurable (shiftedInput N i) (ρ.prod P) := by
  have hin := full_inputs hc
  have hi := catalogue_input_shift hin i
  have hs : Measurable (fun p : Pair => shift i (gradPair p)) :=
    Measurable.of_eval fun x => (measurable_pi_apply (x+i)).comp gradPair_measurable
  exact (hs.comp measurable_fst).aemeasurable.prodMk
    (hi.aemeasurable_fst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

omit [IsProbabilityMeasure ρ] in
/-- Almost surely the bond difference reads off the shifted field and inputs. -/
lemma evolvedBond_ae (hp : PathMaxima) (hc : Clocks P N) (r : Time) (i : ℤ) :
    ∀ᵐ z ∂(ρ.prod P), evolvedBond N r i z =
      (fun q : (ℤ → ℝ × ℝ) × (Counts × Marks) => bondRead r q.1 q.2) (shiftedInput N i z) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event hc)] with z hz
  exact bond_shift hp hz.1 z.1 r i

omit [IsProbabilityMeasure ρ] in
lemma evolvedBond_aemeasurable (hp : PathMaxima) (hc : Clocks P N) (r : Time) (i : ℤ) :
    AEMeasurable (evolvedBond N r i) (ρ.prod P) :=
  (((bondRead_measurable hp r).comp_aemeasurable (shiftedInput_measurable hc i))).congr
    ((evolvedBond_ae hp hc r i).mono fun _ hz => hz.symm)

omit [IsProbabilityMeasure ρ] in
/-- Every bond has the same mean bond difference. -/
theorem bond_stationary (hp : PathMaxima) (hc : Clocks P N) (hρ : JointlyStationary ρ) (r : Time)
    (i : ℤ) :
    ∫⁻ z, ENNReal.ofReal (evolvedBond N r i z) ∂(ρ.prod P) =
      ∫⁻ z, ENNReal.ofReal (evolvedBond N r 0 z) ∂(ρ.prod P) := by
  have hg : Measurable fun q : (ℤ → ℝ × ℝ) × (Counts × Marks) =>
      ENNReal.ofReal (bondRead r q.1 q.2) :=
    ENNReal.measurable_ofReal.comp (bondRead_measurable hp r)
  have key : ∀ d : ℤ, ∫⁻ z, ENNReal.ofReal (evolvedBond N r d z) ∂(ρ.prod P) =
      ∫⁻ q, ENNReal.ofReal (bondRead r q.1 q.2) ∂((ρ.prod P).map (shiftedInput N d)) := by
    intro d
    rw [lintegral_map' hg.aemeasurable (shiftedInput_measurable hc d)]
    refine lintegral_congr_ae ((evolvedBond_ae hp hc r d).mono fun z hz => ?_)
    simp only [hz]
  rw [key i, key 0, shifted_law hc hρ i]

omit [IsProbabilityMeasure ρ] in
/-- The mean window sum is the window length times the mean at bond 0. -/
theorem window_mean (hp : PathMaxima) (hc : Clocks P N) (hρ : JointlyStationary ρ) (r : Time)
    (L : ℕ) :
    ∫⁻ z, ENNReal.ofReal (windowSum L (flowOf (N z.2) z.1.1 r)
        (flowOf (N z.2) z.1.2 r)) ∂(ρ.prod P) =
      (2 * L : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (evolvedBond N r 0 z) ∂(ρ.prod P) := by
  unfold windowSum
  have hm : ∀ i ∈ Finset.Ico (-(L:ℤ)) L, AEMeasurable
      (fun z : Pair × Ω => ENNReal.ofReal (evolvedBond N r i z)) (ρ.prod P) :=
    fun i _ => ENNReal.measurable_ofReal.comp_aemeasurable (evolvedBond_aemeasurable hp hc r i)
  rw [lintegral_congr fun z => ENNReal.ofReal_sum_of_nonneg fun i _ => bondDiff_nonneg _ _ _]
  change ∫⁻ z, ∑ i ∈ Finset.Ico (-(L:ℤ)) L, ENNReal.ofReal (evolvedBond N r i z) ∂(ρ.prod P) = _
  rw [lintegral_finsetSum' _ hm]
  simp_rw [bond_stationary hp hc hρ r]
  rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
  congr 1
  rw [show (L:ℤ) - -(L:ℤ) = ((2 * L : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  push_cast
  ring

/-- The pathwise window bound in cost form. -/
lemma window_cost (hp : PathMaxima) {z : Pair × Ω} (hn : good (N z.2))
    (hd : exactDepth (N z.2)) (L : ℕ) {s t : Time} (hst : s ≤ t) :
    ENNReal.ofReal (windowSum L (flowOf (N z.2) z.1.1 t)
        (flowOf (N z.2) z.1.2 t)) ≤
      ENNReal.ofReal (windowSum L (flowOf (N z.2) z.1.1 s)
        (flowOf (N z.2) z.1.2 s)) + costE N s t L z := by
  set n := N z.2
  set M := bondBound n t z.1 (-(L:ℤ)-1) + bondBound n t z.1 L
  have h1 := bondBound_nonneg n t z.1 (-(L:ℤ)-1)
  have h2 := bondBound_nonneg n t z.1 L
  have hM : ∀ r ∈ Icc s t,
      bondDiff (flowOf n z.1.1 r) (flowOf n z.1.2 r) (-(L:ℤ)-1) ≤ M ∧
      bondDiff (flowOf n z.1.1 r) (flowOf n z.1.2 r) L ≤ M := by
    intro r hr
    exact ⟨le_trans (bond_growth hp hn hd z.1.1 z.1.2 hr.2 _)
        (show bondBound n t z.1 _ ≤ M from le_add_of_nonneg_right h2),
      le_trans (bond_growth hp hn hd z.1.1 z.1.2 hr.2 _)
        (show bondBound n t z.1 _ ≤ M from le_add_of_nonneg_left h1)⟩
  have hw := window_path hn z.1.1 z.1.2 L hst M hM
  have c1 := ring_count hn.1 (-(L:ℤ)) hst
  have c2 := ring_count hn.1 (L:ℤ) hst
  have hW0 : 0 ≤ windowSum L (flowOf n z.1.1 s) (flowOf n z.1.2 s) :=
    Finset.sum_nonneg fun _ _ => bondDiff_nonneg _ _ _
  refine (ENNReal.ofReal_le_ofReal hw).trans ?_
  rw [ENNReal.ofReal_add hW0 (by positivity)]
  gcongr
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add h1 h2, mul_comm]
  unfold costE
  gcongr
  · rw [← Nat.cast_add, ENNReal.ofReal_natCast, ← Nat.cast_add]
    exact_mod_cast Nat.add_le_add c1 c2
  · exact ofReal_bondBound N t z _
  · exact ofReal_bondBound N t z _

omit [IsProbabilityMeasure ρ] in
/-- The window sum, as a sum of bond terms, is a.e. measurable. -/
lemma window_aemeasurable (hp : PathMaxima) (hc : Clocks P N) (r : Time) (L : ℕ) :
    AEMeasurable (fun z : Pair × Ω => ENNReal.ofReal (windowSum L
      (flowOf (N z.2) z.1.1 r) (flowOf (N z.2) z.1.2 r))) (ρ.prod P) := by
  unfold windowSum
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun i _ => bondDiff_nonneg _ _ i]
  exact Finset.aemeasurable_fun_sum _ fun i _ =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (evolvedBond_aemeasurable (ρ := ρ) (P := P) hp hc r i)

theorem flow_contraction (hp : PathMaxima) (hc : Clocks P N) (hρ : JointlyStationary ρ)
    {s t : Time} (hst : s ≤ t) :
    ∫⁻ z, ENNReal.ofReal (evolvedBond N t 0 z) ∂(ρ.prod P) ≤
      ∫⁻ z, ENNReal.ofReal (evolvedBond N s 0 z) ∂(ρ.prod P) := by
  refine le_of_window (mul_lt_top' (pairConst_lt_top hρ s t)) fun L _ => ?_
  rw [← window_mean hp hc hρ t L, ← window_mean hp hc hρ s L]
  calc ∫⁻ z, ENNReal.ofReal (windowSum L (flowOf (N z.2) z.1.1 t)
          (flowOf (N z.2) z.1.2 t)) ∂(ρ.prod P)
      ≤ ∫⁻ z, (ENNReal.ofReal (windowSum L (flowOf (N z.2) z.1.1 s)
          (flowOf (N z.2) z.1.2 s)) + costE N s t L z) ∂(ρ.prod P) := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event hc)] with z hz
        exact window_cost hp hz.1 hz.2 L hst
    _ = _ + _ := lintegral_add_left' (window_aemeasurable hp hc s L) _
    _ ≤ _ := add_le_add le_rfl (cost_mean hc hst hρ L)
  where mul_lt_top' {x : ℝ≥0∞} (hx : x < ∞) : 4 * x < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top hx

omit [IsProbabilityMeasure ρ] in
lemma evolved_zero (hc : Clocks P N) :
    ∀ᵐ z ∂(ρ.prod P), evolvedBond N 0 0 z = |grad z.1.1 0 - grad z.1.2 0| := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (search_event hc)] with z hz
  have e (h : Profile ℝ) : flowOf (N z.2) h 0 = h :=
    flow_init reads_one hz.1.1 (marks full) h le_rfl
  unfold evolvedBond bondDiff
  rw [e, e]
  unfold grad
  congr 1
  ring

/-- **The contraction clause of E2**, from the path maxima of U2. -/
theorem anchorContraction_of (hp : PathMaxima) : AnchorContraction.{u} := by
  intro Ω _ P _ N hc π _ hπ D
  have eD (t : Time) : D t = evolvedBond N t 0 := by
    funext z
    simp only [D, evolvedBond, bondDiff, grad]
    congr 1
    ring
  have h0 : Integrable (evolvedBond N 0 0) (π.prod P) := by
    have hi : Integrable (fun p : Pair => |grad p.1 0 - grad p.2 0|) π :=
      (hπ.2.1.sub hπ.2.2).abs
    exact (hi.comp_fst P).congr ((evolved_zero hc).mono fun z hz => hz.symm)
  have nn (t : Time) : 0 ≤ evolvedBond N t 0 (Ω := Ω) := fun z => bondDiff_nonneg _ _ _
  have hi (t : Time) : Integrable (evolvedBond N t 0) (π.prod P) := by
    refine ⟨(evolvedBond_aemeasurable hp hc t 0).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (nn t))]
    refine (flow_contraction hp hc hπ (zero_le : (0:Time) ≤ t)).trans_lt ?_
    rw [← hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (nn 0))]
    exact h0.2
  simp only [eD]
  refine ⟨hi, fun s t hst => ?_⟩
  dsimp only
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (nn t))
      (hi t).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (nn s))
      (hi s).aestronglyMeasurable]
  refine ENNReal.toReal_mono ?_ (flow_contraction hp hc hπ hst)
  exact ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (nn s))).1 (hi s).2).ne

end TetrominoDeposition.Sh.Equilibrium
