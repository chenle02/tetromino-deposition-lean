/-
Le Chen. T:sh-order, SQ3 unit W2. The spatial moments of the flat anchors at every center, and
their oscillation. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorSquaresTarget
public import TetrominoDeposition.Sh.AnchorMixedTransfer.Gradients
public import TetrominoDeposition.Cell.SpatialOscillationClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.Adjacent

open Graphical Endgame Ages

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

lemma norm_moment {Y : Ω → ℝ} {p m : ℕ} {C : ℝ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (h : MemLp Y (ENNReal.ofReal p) P) (le : lpNorm Y (ENNReal.ofReal p) P ≤ C * √(m : ℝ)) :
    Moment P Y p (C ^ (p : ℝ)) (√(m : ℝ)) := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  have int : Integrable (fun ω => |Y ω| ^ (p : ℝ)) P := by
    simpa [ENNReal.toReal_ofReal p0.le] using
      h.integrable_norm_rpow (ENNReal.ofReal_pos.2 p0).ne' ENNReal.ofReal_ne_top
  have nn : 0 ≤ ∫ ω, |Y ω| ^ (p : ℝ) ∂P := integral_nonneg fun ω => by positivity
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 p0).ne' ENNReal.ofReal_ne_top
    h.aestronglyMeasurable, ENNReal.toReal_ofReal p0.le] at le
  simp only [Real.norm_eq_abs] at le
  have s : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have c0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((Real.rpow_nonneg nn _).trans le) s
  refine ⟨h.aestronglyMeasurable.aemeasurable, int, ?_⟩
  rw [← Real.mul_rpow c0 s.le]
  exact (Real.rpow_inv_le_iff_of_pos nn (by positivity) p0).1 le

variable [IsProbabilityMeasure P] {N : Ω → Counts} {C : ℝ → ℝ}

/-- V1 at every left end, by translation of the clocks. -/
lemma flat_moments (hC : AnchorFlatMoments.{u} C) (hN : Clocks P N) {t : Time} (ht : 0 < t) :
    Cell.SpatialMoments P (fun ω i => anchorScore N t 0 i ω) fun p => C p ^ (p : ℝ) := by
  intro p hp y m hm
  have hy := Transfer.translated_clocks hN y
  obtain ⟨mem, le⟩ := hC p (by exact_mod_cast (by omega : 1 ≤ p)) m hm Ω P _ hy t ht
  obtain ⟨h1, h2, h3⟩ := norm_moment (by omega) hm mem le
  have e : (fun ω => anchorScore (shift y ∘ N) t 0 m ω - anchorScore (shift y ∘ N) t 0 0 ω) =ᵐ[P]
      fun ω => anchorScore N t 0 (y + m) ω - anchorScore N t 0 y ω := by
    filter_upwards [(depth_and_good hN).2, (depth_and_good hy).2] with ω a b
    simp only [anchorScore, Function.comp] at b ⊢
    rw [Transfer.flat_score b, Transfer.flat_score b, Transfer.flat_score a,
      Transfer.flat_score a, Transfer.translated_flat a, Transfer.translated_flat a, zero_add,
      add_comm]
  have e' := e.mono fun ω h => congrArg (fun x : ℝ => |x| ^ (p : ℝ)) h
  exact ⟨h1.congr e, h2.congr e', (integral_congr_ae e').symm.trans_le h3⟩

/-- The first clause of W2. -/
theorem flat_oscillation (h : AnchorSpatialMoments.{u}) : AnchorFlatOscillation.{u} := by
  obtain ⟨⟨-, -, C, -, -, -, -, hC, -, -⟩, -⟩ := h
  intro q hq
  obtain ⟨K, hK, h⟩ := Cell.spatialOscillation.{u}.1 (fun p => C p ^ (p : ℝ)) q hq
  exact ⟨K, hK, fun Ω _ P _ N hN t ht n hn y => h Ω P _ (flat_moments hC hN ht) n hn y⟩

end TetrominoDeposition.Sh.Adjacent
