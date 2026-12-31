/-
Le Chen. Units T6a and T6b of T:goe-flat by the short route: along the scales of a limit the
passages at finitely many moving lattice sites converge jointly to the values of the limit,
and the law of the passages does not change when all labels and levels are shifted.
-/
module

public import TetrominoDeposition.Goe.GeoTight
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal Topology

namespace TetrominoDeposition.Goe
namespace Geo

/-! ### Shifts of the weights -/

/-- The weights seen from the vertex (r, s). -/
def shift (r s : ℤ) (w : Weights) : Weights := fun u => w (u.1 + r, u.2 + s)

lemma shift_measurable (r s : ℤ) : Measurable (shift r s) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

lemma passage_shift (r s : ℤ) (w : Weights) (i l : ℤ) (L : ℕ) (j : ℤ) :
    passage (shift r s w) i l L j = passage w (i + r) (l + s) L (j + r) := by
  induction L generalizing j with
  | zero => rfl
  | succ L ih =>
    have e₁ : j + r = i + r ↔ j = i := by omega
    have e₂ : j + r = i + r + L + 1 ↔ j = i + L + 1 := by omega
    have e₃ : j - 1 + r = j + r - 1 := by ring
    have e₄ : l + L + 1 + s = l + s + L + 1 := by ring
    simp only [passage, ih, e₁, e₂, e₃, shift, e₄]

lemma centred_shift (r s : ℤ) (w : Weights) (i l : ℤ) (L : ℕ) (j : ℤ) :
    centred (shift r s w) i l L j = centred w (i + r) (l + s) L (j + r) := by
  unfold centred
  rw [passage_shift]
  push_cast
  ring

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {w : T → Weights}

omit [IsProbabilityMeasure μ] in
lemma FairWeights.shifted (hw : FairWeights μ w) (r s : ℤ) :
    FairWeights μ fun τ => shift r s (w τ) where
  measurable := (shift_measurable r s).comp hw.measurable
  law u := hw.law _
  independent := hw.independent.precomp (g := fun u : ℤ × ℤ => (u.1 + r, u.2 + s))
    fun u v h => by
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 h.2

omit [IsProbabilityMeasure μ] in
/-- The law of fair weights. -/
lemma FairWeights.map_eq (hw : FairWeights μ w) :
    μ.map w = Measure.infinitePi fun _ => geometricMeasure half := by
  have h := hw.independent.map_fun_eq_infinitePi_map₀ hw.measurable.aemeasurable
  simp only [(hw.law _).map_eq] at h
  exact h

omit [IsProbabilityMeasure μ] in
lemma FairWeights.shift_law (hw : FairWeights μ w) (r s : ℤ) :
    IdentDistrib (fun τ => shift r s (w τ)) w μ μ :=
  ⟨(hw.shifted r s).measurable.aemeasurable, hw.measurable.aemeasurable,
    (hw.shifted r s).map_eq.trans hw.map_eq.symm⟩

/-! ### Finitely many moving sites -/

variable {Ω : Type} [MeasurableSpace Ω] {φ : ℕ → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {k : ℝ → Ω → ℝ → ℝ → ℝ}

/-- A real number moved into the interval. -/
def clamp {R : ℝ} (hR : 1 ≤ R) : ℝ → Icc (-R) R := projIcc (-R) R (by linarith)

/-- **Joint convergence at finitely many sites** that converge to fixed points. -/
theorem GeoLimit.sites (H : GeoLimit μ w φ P k) (hw : FairWeights μ w) {h : ℝ} (dy : IsDyadic h)
    (h₀ : 0 < h) (h₁ : h ≤ 1) {ι : Type} [Fintype ι] {x y : ι → ℝ} {i j : ℕ → ι → ℤ}
    (hi : ∀ a, Tendsto (fun m => site (scale (φ m)) 0 (i m a)) atTop (𝓝 (x a)))
    (hj : ∀ a, Tendsto (fun m => site (scale (φ m)) (levels h (φ m)) (j m a)) atTop (𝓝 (y a))) :
    TendstoInDistribution
      (fun m τ a => scaled (scale (φ m)) (w τ) (levels h (φ m)) (i m a) (j m a)) atTop
      (fun ω a => k h ω (x a) (y a)) (fun _ => μ) P := by
  set R : ℝ := 1 + ∑ a, (|x a| + |y a|) with hRdef
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => by positivity)
  have in₀ (a : ι) : |x a| + |y a| ≤ R - 1 := by
    rw [hRdef, add_sub_cancel_left]
    exact Finset.single_le_sum (f := fun a => |x a| + |y a|) (fun a _ => by positivity)
      (Finset.mem_univ a)
  have inx (a : ι) : |x a| < R := by linarith [in₀ a, abs_nonneg (y a)]
  have iny (a : ι) : |y a| < R := by linarith [in₀ a, abs_nonneg (x a)]
  obtain ⟨I, J, hJ, lim, near⟩ := H.slices h dy h₀ h₁ R hR
  let g : C(Square R, ℝ) × (ι → ℝ × ℝ) → ι → ℝ := fun p a =>
    p.1 (clamp hR (p.2 a).1, clamp hR (p.2 a).2)
  have hg : Continuous g := by
    refine continuous_pi fun a => ?_
    have c₁ : Continuous fun p : C(Square R, ℝ) × (ι → ℝ × ℝ) => clamp hR (p.2 a).1 :=
      continuous_projIcc.comp (by fun_prop)
    have c₂ : Continuous fun p : C(Square R, ℝ) × (ι → ℝ × ℝ) => clamp hR (p.2 a).2 :=
      continuous_projIcc.comp (by fun_prop)
    exact continuous_eval.comp (continuous_fst.prodMk (c₁.prodMk c₂))
  let z : ι → ℝ × ℝ := fun a => (x a, y a)
  let zm : ℕ → ι → ℝ × ℝ := fun m a =>
    (site (scale (φ m)) 0 (i m a), site (scale (φ m)) (levels h (φ m)) (j m a))
  have hz : Tendsto zm atTop (𝓝 z) := tendsto_pi_nhds.2 fun a => (hi a).prodMk_nhds (hj a)
  have hzm : TendstoInMeasure μ (fun m (_ : T) => zm m) atTop fun _ => z :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (.of_forall fun _ => hz)
  have s₁ := lim.continuous_comp_prodMk_of_tendstoInMeasure_const hg hzm
    fun _ => aemeasurable_const
  have s₂ : TendstoInDistribution (fun m τ => g (I m τ, zm m)) atTop
      (fun ω a => k h ω (x a) (y a)) (fun _ => μ) P := by
    refine s₁.congr (fun _ => .rfl) (.of_forall fun ω => funext fun a => ?_)
    have ex : clamp hR (x a) = ⟨x a, abs_le.1 (inx a).le⟩ := projIcc_of_mem _ _
    have ey : clamp hR (y a) = ⟨y a, abs_le.1 (iny a).le⟩ := projIcc_of_mem _ _
    change J ω (clamp hR (x a), clamp hR (y a)) = _
    rw [ex, ey]
    exact hJ ω _ _
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ s₂ ?_ fun m => ?_
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have ev : ∀ᶠ m in atTop, ∀ a, site (scale (φ m)) 0 (i m a) ∈ Icc (-R) R ∧
        site (scale (φ m)) (levels h (φ m)) (j m a) ∈ Icc (-R) R := by
      refine eventually_all.2 fun a => ?_
      exact ((hi a).eventually (Icc_mem_nhds (abs_lt.1 (inx a)).1 (abs_lt.1 (inx a)).2)).and
        ((hj a).eventually (Icc_mem_nhds (abs_lt.1 (iny a)).1 (abs_lt.1 (iny a)).2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (near (ε / 2) (half_pos hε)) (.of_forall fun _ => zero_le) ?_
    filter_upwards [ev] with m hm
    refine measure_mono fun τ hτ hn => ?_
    simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hτ
    refine absurd hτ (not_le.2 (lt_of_le_of_lt ?_ (half_lt_self hε)))
    refine (pi_norm_le_iff_of_nonneg (half_pos hε).le).2 fun a => ?_
    have ex : clamp hR (site (scale (φ m)) 0 (i m a)) = ⟨_, (hm a).1⟩ := projIcc_of_mem _ _
    have ey : clamp hR (site (scale (φ m)) (levels h (φ m)) (j m a)) = ⟨_, (hm a).2⟩ :=
      projIcc_of_mem _ _
    change |_ - I m τ (clamp hR _, clamp hR _)| ≤ ε / 2
    rw [ex, ey]
    exact hn _ _ (hm a).1 (hm a).2
  · exact (Measurable.of_eval fun a =>
      (scaled_measurable _ _ _ _).comp hw.measurable).aemeasurable

/-! ### Rounding -/

lemma unit_tendsto : Tendsto unit atTop atTop := by
  refine Tendsto.const_mul_atTop ell_pos ?_
  exact (tendsto_rpow_atTop (by norm_num)).comp scale_tendsto

/-- Labels at bounded distance from the exact position give sites that converge. -/
lemma site_tendsto {φ : ℕ → ℕ} (hφ : StrictMono φ) {x C : ℝ} {l i : ℕ → ℤ}
    (h : ∀ m, |(i m : ℝ) - (x * unit (φ m) + l m / 3)| ≤ C) :
    Tendsto (fun m => site (scale (φ m)) (l m) (i m)) atTop (𝓝 x) := by
  have hu : Tendsto (fun m => C / unit (φ m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (unit_tendsto.comp hφ.tendsto_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (
    squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hu)
  have u₀ := unit_pos (φ m)
  have e : site (scale (φ m)) (l m) (i m) - x =
      ((i m : ℝ) - (x * unit (φ m) + l m / 3)) / unit (φ m) := by
    change ((i m : ℝ) - l m / 3) / unit (φ m) - x = _
    field_simp
    ring
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos u₀]
  exact div_le_div_of_nonneg_right (h m) u₀.le

end Geo
end TetrominoDeposition.Goe
