/-
Le Chen. B09 exponential moment from a survival tail bound via a countable indicator majorant,
and lintegral product factorization for functionals of modSlab on disjoint consecutive
sub-intervals via past/future independence.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusMainBlock
public import TetrominoDeposition.Cell.PhysicalModulusSlab
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame PhysicalScaleRatio

namespace PhysicalModulus

def expStepC (Cz cz θ : ℝ) : ℝ := Cz * Real.exp (3 * θ - (3 / 2) * cz)

def expRate (cz θ : ℝ) : ℝ := Real.exp (-(cz - θ))

lemma expStepC_pos {Cz cz θ : ℝ} (hCz : 0 < Cz) : 0 < expStepC Cz cz θ := by
  unfold expStepC
  exact mul_pos hCz (Real.exp_pos _)

lemma expRate_pos (cz θ : ℝ) : 0 < expRate cz θ := Real.exp_pos _

lemma expRate_lt_one {cz θ : ℝ} (hθcz : θ < cz) : expRate cz θ < 1 := by
  unfold expRate
  calc Real.exp (-(cz - θ)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

def expTailTerm {Ω : Type*} (Z : Ω → ℝ) (θ : ℝ) (n : ℕ) : Ω → ℝ≥0∞ :=
  match n with
  | 0 => fun _ => ENNReal.ofReal (Real.exp (2 * θ))
  | k + 1 => {ω : Ω | ((k : ℝ) + 2) ≤ Z ω}.indicator
      (fun _ => ENNReal.ofReal (Real.exp (θ * ((k : ℝ) + 3))))

lemma expTailTerm_zero {Ω : Type*} (Z : Ω → ℝ) (θ : ℝ) :
    expTailTerm Z θ 0 = fun _ => ENNReal.ofReal (Real.exp (2 * θ)) := rfl

lemma expTailTerm_succ {Ω : Type*} (Z : Ω → ℝ) (θ : ℝ) (k : ℕ) :
    expTailTerm Z θ (k + 1) =
      {ω : Ω | ((k : ℝ) + 2) ≤ Z ω}.indicator
        (fun _ => ENNReal.ofReal (Real.exp (θ * ((k : ℝ) + 3)))) := rfl

lemma measurable_expTailTerm {Ω : Type*} [MeasurableSpace Ω] {Z : Ω → ℝ}
    (hZ : Measurable Z) (θ : ℝ) (n : ℕ) : Measurable (expTailTerm Z θ n) := by
  cases n with
  | zero =>
      rw [expTailTerm_zero]
      exact measurable_const
  | succ k =>
      rw [expTailTerm_succ]
      exact Measurable.indicator measurable_const
        (measurableSet_le measurable_const hZ)

lemma exp_prod_eq (Cz cz θ : ℝ) (k : ℕ) :
    Real.exp (θ * ((k : ℝ) + 3)) * (Cz * Real.exp (-(cz * ((k : ℝ) + 3 / 2)))) =
      expStepC Cz cz θ * (expRate cz θ) ^ k := by
  have hpow : Real.exp ((k : ℝ) * (-(cz - θ))) = (expRate cz θ) ^ k := by
    unfold expRate
    exact Real.exp_natCast_mul k (-(cz - θ))
  have hexp : Real.exp (θ * ((k : ℝ) + 3)) *
      Real.exp (-(cz * ((k : ℝ) + 3 / 2))) =
      Real.exp (3 * θ - (3 / 2) * cz) * Real.exp ((k : ℝ) * (-(cz - θ))) := by
    calc Real.exp (θ * ((k : ℝ) + 3)) * Real.exp (-(cz * ((k : ℝ) + 3 / 2)))
        = Real.exp (θ * ((k : ℝ) + 3) + (-(cz * ((k : ℝ) + 3 / 2)))) :=
          (Real.exp_add _ _).symm
      _ = Real.exp ((3 * θ - (3 / 2) * cz) + (k : ℝ) * (-(cz - θ))) :=
          congrArg Real.exp (by ring)
      _ = Real.exp (3 * θ - (3 / 2) * cz) * Real.exp ((k : ℝ) * (-(cz - θ))) :=
          Real.exp_add _ _
  calc Real.exp (θ * ((k : ℝ) + 3)) * (Cz * Real.exp (-(cz * ((k : ℝ) + 3 / 2))))
      = Cz * (Real.exp (θ * ((k : ℝ) + 3)) * Real.exp (-(cz * ((k : ℝ) + 3 / 2)))) := by ring
    _ = Cz * (Real.exp (3 * θ - (3 / 2) * cz) * Real.exp ((k : ℝ) * (-(cz - θ)))) :=
        congrArg (fun t : ℝ => Cz * t) hexp
    _ = (Cz * Real.exp (3 * θ - (3 / 2) * cz)) * Real.exp ((k : ℝ) * (-(cz - θ))) := by ring
    _ = expStepC Cz cz θ * Real.exp ((k : ℝ) * (-(cz - θ))) := rfl
    _ = expStepC Cz cz θ * (expRate cz θ) ^ k :=
        congrArg (fun t : ℝ => expStepC Cz cz θ * t) hpow

lemma expTailTerm_pointwise {Ω : Type*} {Z : Ω → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (ω : Ω) :
    ENNReal.ofReal (Real.exp (θ * Z ω)) ≤ ∑' n : ℕ, expTailTerm Z θ n ω := by
  by_cases hy : Z ω ≤ 2
  · have h1 : ENNReal.ofReal (Real.exp (θ * Z ω)) ≤ expTailTerm Z θ 0 ω := by
      rw [expTailTerm_zero]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hy hθ.le
      linarith
    exact le_trans h1 (le_tsum (fun n => expTailTerm Z θ n ω) 0)
  · have hy2 : (2 : ℝ) < Z ω := not_le.mp hy
    set k := ⌊Z ω - 2⌋₊ with hkdef
    have hk1 : (k : ℝ) ≤ Z ω - 2 := by
      rw [hkdef]
      exact Nat.floor_le (by linarith)
    have hk2 : Z ω - 2 < (k : ℝ) + 1 := by
      rw [hkdef]
      exact Nat.lt_floor_add_one (Z ω - 2)
    have hmem : ω ∈ {ω : Ω | ((k : ℝ) + 2) ≤ Z ω} := by
      have h : ((k : ℝ) + 2) ≤ Z ω := by linarith
      exact h
    have hval : expTailTerm Z θ (k + 1) ω =
        ENNReal.ofReal (Real.exp (θ * ((k : ℝ) + 3))) := by
      simp only [expTailTerm_succ, Set.indicator_of_mem hmem]
    have h1 : ENNReal.ofReal (Real.exp (θ * Z ω)) ≤ expTailTerm Z θ (k + 1) ω := by
      rw [hval]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left
        (show Z ω ≤ (k : ℝ) + 3 by linarith only [hk2]) hθ.le
      linarith
    exact le_trans h1 (le_tsum (fun n => expTailTerm Z θ n ω) (k + 1))

def expTermBnd (Cz cz θ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  match n with
  | 0 => ENNReal.ofReal (Real.exp (2 * θ))
  | k + 1 => ENNReal.ofReal (expStepC Cz cz θ) *
      (ENNReal.ofReal (expRate cz θ)) ^ k

def expMomentBound (Cz cz θ : ℝ) : ℝ :=
  Real.exp (2 * θ) + expStepC Cz cz θ * (1 - expRate cz θ)⁻¹

lemma tail_exp_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {Cz cz θ : ℝ}
    (hZ : Measurable Z) (hCz : 0 < Cz) (_hcz : 0 < cz) (hθ : 0 < θ) (hθcz : θ < cz)
    (hTail : ∀ h : ℝ, 1 ≤ h → P.real {ω | h < Z ω} ≤ Cz * Real.exp (-(cz * h))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Z ω)) ∂P) ≤
      ENNReal.ofReal (expMomentBound Cz cz θ) := by
  have hqpos := expRate_pos cz θ
  have hqlt := expRate_lt_one hθcz
  have hpoint : ∀ ω : Ω, ENNReal.ofReal (Real.exp (θ * Z ω)) ≤
      ∑' n : ℕ, expTailTerm Z θ n ω := expTailTerm_pointwise hθ
  have hl1 : (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Z ω)) ∂P) ≤
      ∫⁻ ω, ∑' n : ℕ, expTailTerm Z θ n ω ∂P := lintegral_mono hpoint
  rw [lintegral_tsum (μ := P) (f := expTailTerm Z θ)
    (fun n => (measurable_expTailTerm hZ θ n).aemeasurable)] at hl1
  have hterm : ∀ n : ℕ, (∫⁻ ω, expTailTerm Z θ n ω ∂P) ≤ expTermBnd Cz cz θ n := by
    intro n
    cases n with
    | zero =>
        have hl0 : (∫⁻ ω, expTailTerm Z θ 0 ω ∂P) = ENNReal.ofReal (Real.exp (2 * θ)) := by
          change (∫⁻ _ : Ω, ENNReal.ofReal (Real.exp (2 * θ)) ∂P) = _
          rw [lintegral_const, measure_univ, mul_one]
        rw [hl0]
        exact le_rfl
    | succ k =>
        have hBk : MeasurableSet {ω : Ω | ((k : ℝ) + 2) ≤ Z ω} :=
          measurableSet_le measurable_const hZ
        have hl_eq : (∫⁻ ω, expTailTerm Z θ (k + 1) ω ∂P) =
            ENNReal.ofReal (Real.exp (θ * ((k : ℝ) + 3))) *
              P {ω : Ω | ((k : ℝ) + 2) ≤ Z ω} := by
          rw [expTailTerm_succ, lintegral_indicator_const hBk]
        have hsub : {ω : Ω | ((k : ℝ) + 2) ≤ Z ω} ⊆
            {ω : Ω | ((k : ℝ) + 3 / 2) < Z ω} := by
          intro ω hω
          have h : ((k : ℝ) + 2) ≤ Z ω := hω
          have h' : ((k : ℝ) + 3 / 2) < Z ω := by linarith
          exact h'
        have hreal := measureReal_mono (μ := P) hsub
        have htail := hTail ((k : ℝ) + 3 / 2) (by
          have h : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith)
        have hreal' : P.real {ω : Ω | ((k : ℝ) + 2) ≤ Z ω} ≤
            Cz * Real.exp (-(cz * ((k : ℝ) + 3 / 2))) := le_trans hreal htail
        rw [measureReal_def] at hreal'
        have hle1 := ENNReal.ofReal_le_ofReal hreal'
        rw [ENNReal.ofReal_toReal (measure_ne_top P _)] at hle1
        calc (∫⁻ ω, expTailTerm Z θ (k + 1) ω ∂P)
            = ENNReal.ofReal (Real.exp (θ * ((k : ℝ) + 3))) *
                P {ω : Ω | ((k : ℝ) + 2) ≤ Z ω} := hl_eq
          _ ≤ ENNReal.ofReal (Real.exp (θ * ((k : ℝ) + 3))) *
                ENNReal.ofReal (Cz * Real.exp (-(cz * ((k : ℝ) + 3 / 2)))) :=
              mul_le_mul' le_rfl hle1
          _ = ENNReal.ofReal (Real.exp (θ * ((k : ℝ) + 3)) *
                (Cz * Real.exp (-(cz * ((k : ℝ) + 3 / 2))))) :=
              (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
          _ = ENNReal.ofReal (expStepC Cz cz θ * (expRate cz θ) ^ k) := by
              rw [exp_prod_eq]
          _ = expTermBnd Cz cz θ (k + 1) := by
              rw [expTermBnd, ENNReal.ofReal_mul (expStepC_pos hCz).le,
                ENNReal.ofReal_pow hqpos.le k]
  have hl2 := tsum_le_tsum (f := fun n => ∫⁻ ω, expTailTerm Z θ n ω ∂P)
    (g := expTermBnd Cz cz θ) (fun n => hterm n)
  have hsplit : (∑' n, expTermBnd Cz cz θ n) =
      ENNReal.ofReal (Real.exp (2 * θ)) +
        ∑' k : ℕ, ENNReal.ofReal (expStepC Cz cz θ) *
          (ENNReal.ofReal (expRate cz θ)) ^ k :=
    tsum_eq_zero_add' CompleteLattice.summable
  have hgeom : (∑' k : ℕ, ENNReal.ofReal (expStepC Cz cz θ) *
      (ENNReal.ofReal (expRate cz θ)) ^ k) =
      ENNReal.ofReal (expStepC Cz cz θ) *
        (1 - ENNReal.ofReal (expRate cz θ))⁻¹ := by
    calc (∑' k : ℕ, ENNReal.ofReal (expStepC Cz cz θ) *
        (ENNReal.ofReal (expRate cz θ)) ^ k)
        = ENNReal.ofReal (expStepC Cz cz θ) *
            (∑' k : ℕ, (ENNReal.ofReal (expRate cz θ)) ^ k) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (expStepC Cz cz θ) *
            (1 - ENNReal.ofReal (expRate cz θ))⁻¹ := by
          rw [ENNReal.tsum_geometric]
  have hsubE : (1 : ℝ≥0∞) - ENNReal.ofReal (expRate cz θ) =
      ENNReal.ofReal (1 - expRate cz θ) := by
    have h := ENNReal.ofReal_sub (1 : ℝ) hqpos.le
    rw [ENNReal.ofReal_one] at h
    exact h.symm
  have hinvE : (1 - ENNReal.ofReal (expRate cz θ))⁻¹ =
      ENNReal.ofReal ((1 - expRate cz θ)⁻¹) := by
    calc (1 - ENNReal.ofReal (expRate cz θ))⁻¹
        = (ENNReal.ofReal (1 - expRate cz θ))⁻¹ := congrArg (fun x : ℝ≥0∞ => x⁻¹) hsubE
      _ = ENNReal.ofReal ((1 - expRate cz θ)⁻¹) :=
          (ENNReal.ofReal_inv_of_pos (by linarith)).symm
  have hB0 : 0 ≤ Real.exp (2 * θ) := (Real.exp_pos _).le
  have hB1 : 0 ≤ expStepC Cz cz θ * (1 - expRate cz θ)⁻¹ := by
    apply mul_nonneg (expStepC_pos hCz).le
    exact inv_nonneg.mpr (by linarith)
  unfold expMomentBound at *
  rw [hsplit, hgeom, hinvE] at hl2
  rw [← ENNReal.ofReal_mul (expStepC_pos hCz).le, ← ENNReal.ofReal_add hB0 hB1] at hl2
  exact le_trans hl1 hl2

lemma lintegral_prod_slabs_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) (g : ℕ → (Counts × Marks) → ℝ≥0∞)
    (hg : ∀ j, Measurable (g j)) (ts : ℕ → Time) (d : Time) (hts : Monotone ts)
    (hts_add : ∀ j, ts j + d = ts (j + 1)) :
    ∀ m : ℕ, (∫⁻ ω, (∏ j ∈ Finset.range m,
      g j (modSlab (N ω) (marks (M ω)) (ts j) (ts (j + 1)))) ∂P) =
      ∏ j ∈ Finset.range m, ∫⁻ ω,
        g j (modSlab (N ω) (marks (M ω)) (ts j) (ts (j + 1))) ∂P := by
  have hmono_ae : ∀ᵐ ω ∂P, ∀ i, Monotone (N ω i) := by
    filter_upwards [hM.1.2.1] with ω hω i
    exact (hω i).2.1
  have hmeas_F : ∀ j : ℕ, Measurable (fun ω =>
      g j (modSlab (N ω) (marks (M ω)) (ts j) (ts (j + 1)))) := by
    intro j
    exact (hg j).comp ((measurable_modSlab_pair (ts j) (ts (j + 1))).comp
      (hM.1.1.prodMk (marks_meas.comp hM.2.1)))
  intro m
  induction m with
  | zero =>
      simp [lintegral_const]
  | succ m ih =>
      have hprod_eq : ∀ ω : Ω, (∏ j ∈ Finset.range (m + 1),
          g j (modSlab (N ω) (marks (M ω)) (ts j) (ts (j + 1)))) =
          (∏ j ∈ Finset.range m, g j (modSlab (N ω) (marks (M ω)) (ts j) (ts (j + 1)))) *
            g m (modSlab (N ω) (marks (M ω)) (ts m) (ts (m + 1))) :=
        fun ω => Finset.prod_range_succ _ m
      have hRHS : (∏ j ∈ Finset.range (m + 1), ∫⁻ ω,
          g j (modSlab (N ω) (marks (M ω)) (ts j) (ts (j + 1))) ∂P) =
          (∏ j ∈ Finset.range m, ∫⁻ ω,
            g j (modSlab (N ω) (marks (M ω)) (ts j) (ts (j + 1))) ∂P) *
            ∫⁻ ω, g m (modSlab (N ω) (marks (M ω)) (ts m) (ts (m + 1))) ∂P :=
        Finset.prod_range_succ _ m
      have hmeas_P : Measurable (fun ω => ∏ j ∈ Finset.range m,
          g j (modSlab (N ω) (marks (M ω)) (ts j) (ts (j + 1)))) :=
        Finset.measurable_prod _ (fun j _ => hmeas_F j)
      have hHpast_meas : Measurable (fun rec : Counts × Marks =>
          ∏ j ∈ Finset.range m, g j (modSlab rec.1 rec.2 (ts j) (ts (j + 1)))) := by
        apply Finset.measurable_prod
        intro j _
        exact (hg j).comp (measurable_modSlab_pair (ts j) (ts (j + 1)))
      have hHfut_meas : Measurable (fun rec : Counts × Marks =>
          g m (modSlab rec.1 rec.2 0 d)) :=
        (hg m).comp (measurable_modSlab_pair 0 d)
      have hbase_ind := record_past_future_indep hM (ts m)
      have hcomp_ind := hbase_ind.comp hHpast_meas hHfut_meas
      have h1 : ((fun rec : Counts × Marks =>
            ∏ j ∈ Finset.range m, g j (modSlab rec.1 rec.2 (ts j) (ts (j + 1)))) ∘
            (fun ω => stopped (N ω) (marks (M ω)) (ts m))) =ᵐ[P]
          (fun ω => ∏ j ∈ Finset.range m,
            g j (modSlab (N ω) (marks (M ω)) (ts j) (ts (j + 1)))) := by
        filter_upwards [hmono_ae] with ω hω
        apply Finset.prod_congr rfl
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have hec : ts (j + 1) ≤ ts m := hts (by omega)
        exact congrArg (g j) (modSlab_through_stopped hω (marks (M ω))
          (ts j) (ts (j + 1)) (ts m) hec).symm
      have h2 : ((fun rec : Counts × Marks =>
            g m (modSlab rec.1 rec.2 0 d)) ∘
            (fun ω => resumeAt (ts m) (N ω, marks (M ω)))) =ᵐ[P]
          (fun ω => g m (modSlab (N ω) (marks (M ω)) (ts m) (ts (m + 1)))) := by
        filter_upwards [hmono_ae] with ω hω
        have hd : (0 : Time) ≤ d := by positivity
        have hres := modSlab_through_resume hω (marks (M ω)) (ts m) 0 d hd
        have hw_eq : modSlab (N ω) (marks (M ω)) (ts m + 0) (ts m + d) =
            modSlab (N ω) (marks (M ω)) (ts m) (ts (m + 1)) := by
          rw [add_zero, hts_add m]
        have hfin : modSlab (resumeAt (ts m) (N ω, marks (M ω))).1
            (resumeAt (ts m) (N ω, marks (M ω))).2 0 d =
            modSlab (N ω) (marks (M ω)) (ts m) (ts (m + 1)) :=
          hres.symm.trans hw_eq
        exact congrArg (g m) hfin
      have hindep : IndepFun
          (fun ω => ∏ j ∈ Finset.range m,
            g j (modSlab (N ω) (marks (M ω)) (ts j) (ts (j + 1))))
          (fun ω => g m (modSlab (N ω) (marks (M ω)) (ts m) (ts (m + 1)))) P :=
        hcomp_ind.congr h1 h2
      rw [lintegral_congr_ae (Filter.Eventually.of_forall hprod_eq), hRHS,
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (μ := P)
        (f := fun ω => ∏ j ∈ Finset.range m,
          g j (modSlab (N ω) (marks (M ω)) (ts j) (ts (j + 1))))
        (g := fun ω => g m (modSlab (N ω) (marks (M ω)) (ts m) (ts (m + 1))))
        hmeas_P.aemeasurable (hmeas_F m).aemeasurable hindep, ih]

end PhysicalModulus

end TetrominoDeposition.Cell
