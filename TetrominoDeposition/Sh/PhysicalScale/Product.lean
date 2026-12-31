/-
Le Chen. II, Chapter 20. Square adaptation of Sh.UprightRatiosProofProduct.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Data

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Modulus

open Cell Endgame Function Cell.PhysicalScaleRatio Cell.PhysicalModulus
open scoped ENNReal Classical

lemma lintegral_prod_slabs_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hM : Clocks P N) (g : ℕ → (Counts × Marks) → ℝ≥0∞)
    (hg : ∀ j, Measurable (g j)) (ts : ℕ → Time) (d : Time) (hts : Monotone ts)
    (hts_add : ∀ j, ts j + d = ts (j + 1)) :
    ∀ m : ℕ, (∫⁻ ω, (∏ j ∈ Finset.range m,
      g j (modSlab (N ω) PhysicalScale.M (ts j) (ts (j + 1)))) ∂P) =
      ∏ j ∈ Finset.range m, ∫⁻ ω,
        g j (modSlab (N ω) PhysicalScale.M (ts j) (ts (j + 1))) ∂P := by
  have hmono_ae : ∀ᵐ ω ∂P, ∀ i, Monotone (N ω i) := by
    filter_upwards [hM.2.1] with ω hω i
    exact (hω i).2.1
  have hmeas_F : ∀ j : ℕ, Measurable (fun ω =>
      g j (modSlab (N ω) PhysicalScale.M (ts j) (ts (j + 1)))) := by
    intro j
    exact (hg j).comp ((measurable_modSlab_pair (ts j) (ts (j + 1))).comp
      (hM.1.prodMk (measurable_const (a := PhysicalScale.M))))
  intro m
  induction m with
  | zero =>
      simp [lintegral_const]
  | succ m ih =>
      have hprod_eq : ∀ ω : Ω, (∏ j ∈ Finset.range (m + 1),
          g j (modSlab (N ω) PhysicalScale.M (ts j) (ts (j + 1)))) =
          (∏ j ∈ Finset.range m, g j (modSlab (N ω) PhysicalScale.M (ts j) (ts (j + 1)))) *
            g m (modSlab (N ω) PhysicalScale.M (ts m) (ts (m + 1))) :=
        fun ω => Finset.prod_range_succ _ m
      have hRHS : (∏ j ∈ Finset.range (m + 1), ∫⁻ ω,
          g j (modSlab (N ω) PhysicalScale.M (ts j) (ts (j + 1))) ∂P) =
          (∏ j ∈ Finset.range m, ∫⁻ ω,
            g j (modSlab (N ω) PhysicalScale.M (ts j) (ts (j + 1))) ∂P) *
            ∫⁻ ω, g m (modSlab (N ω) PhysicalScale.M (ts m) (ts (m + 1))) ∂P :=
        Finset.prod_range_succ _ m
      have hmeas_P : Measurable (fun ω => ∏ j ∈ Finset.range m,
          g j (modSlab (N ω) PhysicalScale.M (ts j) (ts (j + 1)))) :=
        Finset.measurable_prod _ (fun j _ => hmeas_F j)
      have hHpast_meas : Measurable (fun rec : Counts × Marks =>
          ∏ j ∈ Finset.range m, g j (modSlab rec.1 rec.2 (ts j) (ts (j + 1)))) := by
        apply Finset.measurable_prod
        intro j _
        exact (hg j).comp (measurable_modSlab_pair (ts j) (ts (j + 1)))
      have hHfut_meas : Measurable (fun rec : Counts × Marks =>
          g m (modSlab rec.1 rec.2 0 d)) :=
        (hg m).comp (measurable_modSlab_pair 0 d)
      have hbase_ind := record_indep hM (ts m)
      have hcomp_ind := hbase_ind.comp hHpast_meas hHfut_meas
      have h1 : ((fun rec : Counts × Marks =>
            ∏ j ∈ Finset.range m, g j (modSlab rec.1 rec.2 (ts j) (ts (j + 1)))) ∘
            (fun ω => stopped (N ω) PhysicalScale.M (ts m))) =ᵐ[P]
          (fun ω => ∏ j ∈ Finset.range m,
            g j (modSlab (N ω) PhysicalScale.M (ts j) (ts (j + 1)))) := by
        filter_upwards [hmono_ae] with ω hω
        apply Finset.prod_congr rfl
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have hec : ts (j + 1) ≤ ts m := hts (by omega)
        exact congrArg (g j) (modSlab_through_stopped hω PhysicalScale.M
          (ts j) (ts (j + 1)) (ts m) hec).symm
      have h2 : ((fun rec : Counts × Marks =>
            g m (modSlab rec.1 rec.2 0 d)) ∘
            (fun ω => resumeAt (ts m) (N ω, PhysicalScale.M))) =ᵐ[P]
          (fun ω => g m (modSlab (N ω) PhysicalScale.M (ts m) (ts (m + 1)))) := by
        filter_upwards [hmono_ae] with ω hω
        have hd : (0 : Time) ≤ d := by positivity
        have hres := modSlab_through_resume hω PhysicalScale.M (ts m) 0 d hd
        have hw_eq : modSlab (N ω) PhysicalScale.M (ts m + 0) (ts m + d) =
            modSlab (N ω) PhysicalScale.M (ts m) (ts (m + 1)) := by
          rw [add_zero, hts_add m]
        have hfin : modSlab (resumeAt (ts m) (N ω, PhysicalScale.M)).1
            (resumeAt (ts m) (N ω, PhysicalScale.M)).2 0 d =
            modSlab (N ω) PhysicalScale.M (ts m) (ts (m + 1)) :=
          hres.symm.trans hw_eq
        exact congrArg (g m) hfin
      have hindep : IndepFun
          (fun ω => ∏ j ∈ Finset.range m,
            g j (modSlab (N ω) PhysicalScale.M (ts j) (ts (j + 1))))
          (fun ω => g m (modSlab (N ω) PhysicalScale.M (ts m) (ts (m + 1)))) P :=
        hcomp_ind.congr h1 h2
      rw [lintegral_congr_ae (Filter.Eventually.of_forall hprod_eq), hRHS,
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (μ := P)
        (f := fun ω => ∏ j ∈ Finset.range m,
          g j (modSlab (N ω) PhysicalScale.M (ts j) (ts (j + 1))))
        (g := fun ω => g m (modSlab (N ω) PhysicalScale.M (ts m) (ts (m + 1))))
        hmeas_P.aemeasurable (hmeas_F m).aemeasurable hindep, ih]

lemma lintegral_rev_chain_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hM : Clocks P N)
    (g : ℕ → ℤ → ℤ → Counts × Marks → ℝ≥0∞)
    (hg : ∀ p a b, Measurable (g p a b))
    (ts : ℕ → Time) (d : Time) (hts : Monotone ts)
    (hts_add : ∀ j, ts j + d = ts (j + 1))
    (Mbd : ℤ → ℤ → ℝ≥0∞) (A B : ℕ → ℤ) :
    ∀ (m : ℕ),
      (∀ p a b, (∫⁻ ω, g p a b
        (modSlab (N ω) PhysicalScale.M (ts p) (ts (p + 1))) ∂P) ≤ Mbd a b) →
      (∫⁻ ω, (∏ j ∈ Finset.range m,
        g (m - 1 - j) (A j) (B j)
          (modSlab (N ω) PhysicalScale.M (ts (m - 1 - j))
            (ts (m - 1 - j + 1)))) ∂P) ≤
        ∏ j ∈ Finset.range m, Mbd (A j) (B j) := by
  intro m hg_l
  set g' : ℕ → Counts × Marks → ℝ≥0∞ :=
    fun p r => g p (A (m - 1 - p)) (B (m - 1 - p)) r with hg'def
  have hg'meas : ∀ p, Measurable (g' p) := fun p => hg p _ _
  have hprod_eq : ∀ ω : Ω,
      (∏ j ∈ Finset.range m,
        g (m - 1 - j) (A j) (B j)
          (modSlab (N ω) PhysicalScale.M (ts (m - 1 - j))
            (ts (m - 1 - j + 1)))) =
      (∏ p ∈ Finset.range m,
        g' p (modSlab (N ω) PhysicalScale.M (ts p) (ts (p + 1)))) := by
    intro ω
    rw [← Finset.prod_range_reflect (fun j =>
      g (m - 1 - j) (A j) (B j)
        (modSlab (N ω) PhysicalScale.M (ts (m - 1 - j))
          (ts (m - 1 - j + 1)))) m]
    apply Finset.prod_congr rfl
    intro p hp
    have hpm : p < m := Finset.mem_range.mp hp
    have hidx : m - 1 - (m - 1 - p) = p := by omega
    simp only [g']
    rw [hidx]
  rw [lintegral_congr_ae (Filter.Eventually.of_forall hprod_eq),
    lintegral_prod_slabs_eq hM g' hg'meas ts d hts hts_add m]
  have hprod_le : (∏ p ∈ Finset.range m, ∫⁻ ω,
      g' p (modSlab (N ω) PhysicalScale.M (ts p) (ts (p + 1))) ∂P) ≤
      ∏ p ∈ Finset.range m, Mbd (A (m - 1 - p)) (B (m - 1 - p)) := by
    apply Finset.prod_le_prod
    intro p hp
    have hgp := hg_l p (A (m - 1 - p)) (B (m - 1 - p))
    simpa only [hg'def] using hgp
  refine le_trans hprod_le ?_
  exact le_of_eq (Finset.prod_range_reflect (fun j => Mbd (A j) (B j)) m)

end Modulus

end TetrominoDeposition.Sh.PhysicalScale
