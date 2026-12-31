/-
Le Chen. Towards L:mix-tilt: an exponential moment for the paths of one
block that start in one cell gives, block by block, the one for N blocks. The records of the
blocks are independent, and a change by j cells costs a factor that is summable in j. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PathPiece
public import TetrominoDeposition.Mix.PathMotionTarget
import TetrominoDeposition.Mix.PathChain
import TetrominoDeposition.Mix.TiltedCut
import TetrominoDeposition.Mix.PathMotion
import TetrominoDeposition.Cell.PhysicalModulusSlab

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.TiltedMean

open Ages (Diagram)
open Graphical Cell
open PathMotion (runs gain gain_add runs_cut physical_mono slab_slab)
open Cell.PhysicalModulus (measurable_modSlab_pair record_past_future_indep
  modSlab_through_resume modSlab_through_stopped)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The tilted value of a path, less t g. -/
def value (w t : ℝ) (x y q : ℤ) : ℝ := w * ((x:ℝ) - y) + gain X t q

lemma value_add (w s t : ℝ) (x y z p q : ℤ) :
    value X w (s + t) x y (p + q) = value X w s x z p + value X w t z y q := by
  unfold value
  rw [gain_add]
  ring

lemma slab_meas (e t : ℝ) : Measurable (slabRecord X e t) :=
  (measurable_modSlab_pair _ _).comp (X.clocks.1.1.prodMk (marks_meas.comp X.clocks.2.1))

lemma mono_ae : ∀ᵐ ω ∂X.law, ∀ i, Monotone (X.N ω i) := by
  filter_upwards [X.clocks.1.2.1] with ω hω i
  exact (hω i).2.1

lemma slabs_indep {e s t : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IndepFun (slabRecord X e s) (slabRecord X (e + s) t) X.law := by
  have hle : X.physical e ≤ X.physical (e + s) := physical_mono X (by linarith)
  have hc := (record_past_future_indep X.clocks (X.physical (e + s))).comp
    (measurable_modSlab_pair (X.physical e) (X.physical (e + s)))
    (measurable_modSlab_pair 0 (X.physical t))
  refine hc.congr ?_ ?_
  · filter_upwards [mono_ae X] with ω hω
    exact (modSlab_through_stopped hω (marks (X.B ω)) _ _ _ le_rfl).symm
  · filter_upwards [mono_ae X] with ω hω
    have h := modSlab_through_resume hω (marks (X.B ω)) (X.physical (e + s)) 0 (X.physical t) bot_le
    rw [add_zero, ← X.physical_add (add_nonneg he hs) ht] at h
    exact h.symm

/-- The record of a part of a slab, read from the record of the slab. -/
def subslab (a b : ℝ) (r : Counts × Marks) : Counts × Marks :=
  modSlab r.1 r.2 (X.physical a) (X.physical b)

lemma subslab_meas (a b : ℝ) : Measurable (subslab X a b) := measurable_modSlab_pair _ _

lemma subslab_eq {e t a b : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) {ω : S}
    (hω : ∀ i, Monotone (X.N ω i)) :
    subslab X a b (slabRecord X e t ω) = slabRecord X (e + a) (b - a) ω := by
  have h := slab_slab hω (marks (X.B ω)) (w := X.physical e) (physical_mono X hab)
    (physical_mono X hb)
  unfold subslab slabRecord
  rw [X.physical_add he (ha.trans (hab.trans hb)), h, X.physical_add he ha,
    show e + a + (b - a) = e + b by ring, X.physical_add he (ha.trans hab)]

/-- For each cell there is one variable, read from the record of the block, above exp(κ V) for all
paths of duration t that start in the cell. Its mean is at most M. -/
def CellBound (w l c κ t : ℝ) (M : ℝ≥0∞) : Prop :=
  ∀ e z : ℝ, 0 ≤ e → ∃ V : Counts × Marks → ℝ≥0∞, Measurable V ∧ (∀ r, V r ≠ 0) ∧
    ∫⁻ ω, V (slabRecord X e t ω) ∂X.law ≤ M ∧
      ∀ᵐ ω ∂X.law, ∀ (cs : List ℤ) (x y q : ℤ), runs X ω e (e + t) cs x y q →
        |(y:ℝ) - z| ≤ c / 2 →
          ENNReal.ofReal (Real.exp (κ * (value X w t x y q + l * |(x:ℝ) - y|))) ≤
            V (slabRecord X e t ω)

/-- The factor of a change by j cells. -/
def stepWeight (b : ℝ) (j : ℤ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(b * (|(j:ℝ)| - 1))))

lemma near_cell {c : ℝ} (hc : 0 < c) (z : ℝ) (x : ℤ) : ∃ j : ℤ, |(x:ℝ) - (z + j * c)| ≤ c / 2 := by
  refine ⟨round (((x:ℝ) - z) / c), ?_⟩
  have h := abs_sub_round (((x:ℝ) - z) / c)
  have e : (x:ℝ) - (z + round (((x:ℝ) - z) / c) * c) =
      (((x:ℝ) - z) / c - round (((x:ℝ) - z) / c)) * c := by field_simp; ring
  rw [e, abs_mul, abs_of_pos hc]
  nlinarith

lemma step_far {c z : ℝ} (hc : 0 < c) {x y j : ℤ} (hy : |(y:ℝ) - z| ≤ c / 2)
    (hx : |(x:ℝ) - (z + j * c)| ≤ c / 2) : c * (|(j:ℝ)| - 1) ≤ |(x:ℝ) - y| := by
  have h₁ : |(j:ℝ) * c| ≤ |(x:ℝ) - y| + |(y:ℝ) - z| + |(x:ℝ) - (z + j * c)| := by
    have e : (j:ℝ) * c = ((x:ℝ) - y) + ((y:ℝ) - z) - ((x:ℝ) - (z + j * c)) := by ring
    calc |(j:ℝ) * c| = _ := congrArg _ e
      _ ≤ _ := (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_mul, abs_of_pos hc] at h₁
  linarith

/-- **N blocks.** -/
theorem blocks {w l c κ t : ℝ} {M : ℝ≥0∞} (hl : 0 ≤ l) (hc : 0 < c) (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (h : CellBound X w l c κ t M) :
    ∀ N : ℕ, CellBound X w 0 c κ (N * t) ((M * ∑' j : ℤ, stepWeight (κ * l * c) j) ^ N) := by
  have := X.prob
  intro N
  induction N with
  | zero =>
    intro e z he
    refine ⟨fun _ => 1, measurable_const, fun _ => one_ne_zero, by simp, ?_⟩
    refine Filter.Eventually.of_forall fun ω cs x y q hq _ => ?_
    rw [Nat.cast_zero, zero_mul, add_zero] at hq
    unfold runs at hq
    rw [Ioc_self] at hq
    cases hq with
    | stop _ => simp [value, gain]
    | step hu => exact absurd (by assumption) (notMem_empty _)
  | succ N ih =>
    intro e z he
    have hNt : 0 ≤ (N:ℝ) * t := by positivity
    have hNs : ((N+1 : ℕ):ℝ) * t = N * t + t := by push_cast; ring
    obtain ⟨V, hV, hV₀, hVi, hVb⟩ := h (e + N * t) z (by positivity)
    choose W hW hW₀ hWi hWb using fun j : ℤ => ih e (z + j * c) he
    let R : Counts × Marks → ℝ≥0∞ := fun r => ∑' j : ℤ, stepWeight (κ * l * c) j * W j r
    have hR : Measurable R := Measurable.tsum fun j => (hW j).const_mul _
    refine ⟨fun r => V (subslab X (N * t) (N * t + t) r) * R (subslab X 0 (N * t) r),
      (hV.comp (subslab_meas X _ _)).mul (hR.comp (subslab_meas X _ _)), fun r => ?_, ?_, ?_⟩
    · refine mul_ne_zero (hV₀ _) fun h₀ => ?_
      have h₁ := tsum_eq_zero_iff.1 h₀ 0
      refine mul_ne_zero ?_ (hW₀ 0 _) h₁
      exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    · have hae : ∀ᵐ ω ∂X.law,
          V (subslab X (N * t) (N * t + t) (slabRecord X e ((N+1 : ℕ) * t) ω)) *
            R (subslab X 0 (N * t) (slabRecord X e ((N+1 : ℕ) * t) ω)) =
          R (slabRecord X e (N * t) ω) * V (slabRecord X (e + N * t) t ω) := by
        filter_upwards [mono_ae X] with ω hω
        rw [hNs, subslab_eq X he hNt (by linarith) le_rfl hω,
          subslab_eq X he le_rfl hNt (by linarith) hω, add_sub_cancel_left, add_zero, sub_zero,
          mul_comm]
      rw [lintegral_congr_ae hae]
      have hi := (slabs_indep X he hNt ht).comp hR hV
      have hm := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (hR.comp (slab_meas X e (N * t))) (hV.comp (slab_meas X (e + N * t) t)) hi
      refine (le_of_eq hm).trans ?_
      have hRi : ∫⁻ ω, R (slabRecord X e (N * t) ω) ∂X.law ≤
          (∑' j : ℤ, stepWeight (κ * l * c) j) *
            (M * ∑' j : ℤ, stepWeight (κ * l * c) j) ^ N := by
        refine (lintegral_tsum fun j =>
          (((hW j).const_mul _).comp (slab_meas X e (N * t))).aemeasurable).trans_le ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun j => ?_
        refine (lintegral_const_mul _ ((hW j).comp (slab_meas X e (N * t)))).trans_le ?_
        exact mul_le_mul' le_rfl (hWi j)
      calc _ ≤ ((∑' j : ℤ, stepWeight (κ * l * c) j) *
            (M * ∑' j : ℤ, stepWeight (κ * l * c) j) ^ N) * M := mul_le_mul' hRi hVi
        _ = _ := by ring
    · filter_upwards [hVb, ae_all_iff.2 hWb, mono_ae X] with ω h₁ h₂ hω cs x y q hq hy
      rw [hNs, subslab_eq X he hNt (by linarith) le_rfl hω,
        subslab_eq X he le_rfl hNt (by linarith) hω, add_sub_cancel_left, add_zero, sub_zero]
      rw [hNs, ← add_assoc] at hq
      obtain ⟨v, l₁, l₂, p, k, hq₁, hq₂, -, rfl⟩ :=
        runs_cut X (by linarith : e ≤ e + N * t) (by linarith) hq
      obtain ⟨j, hj⟩ := near_cell hc z v
      have h₃ := h₁ l₁ v y k hq₁ hy
      have h₄ := h₂ j l₂ x v p hq₂ hj
      have h₅ := step_far hc hy hj
      have h₆ : κ * (value X w (N * t + t) x y (p + k) + 0 * |(x:ℝ) - y|) ≤
          κ * (value X w t v y k + l * |(v:ℝ) - y|) + (-(κ * l * c * (|(j:ℝ)| - 1)) +
            κ * (value X w (N * t) x v p + 0 * |(x:ℝ) - v|)) := by
        rw [value_add X w (N * t) t x y v p k]
        have := mul_le_mul_of_nonneg_left h₅ (mul_nonneg hκ hl)
        linarith
      refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h₆)).trans ?_
      rw [Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine mul_le_mul' h₃ (le_trans ?_
        (le_tsum (f := fun j => stepWeight (κ * l * c) j * W j (slabRecord X e (N * t) ω)) j))
      exact mul_le_mul' le_rfl h₄

end TetrominoDeposition.Mix.TiltedMean
