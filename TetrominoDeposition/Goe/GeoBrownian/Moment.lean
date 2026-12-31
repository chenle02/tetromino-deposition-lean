/- Le Chen. The forward objective has a uniformly bounded second moment. The conversion from
the L² estimate follows CandidateMeanIdentification. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Peak
public import TetrominoDeposition.Goe.GeoBrownian.Linear
public import TetrominoDeposition.Goe.Supply.TailMoment

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace TetrominoDeposition.Goe.Geo.Tilt

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {w : T → Weights} {φ : ℕ → ℕ} {h : ℝ}

lemma scale_top (hφ : StrictMono φ) : Tendsto (fun m => scale (φ m)) atTop atTop := by
  refine Tendsto.comp (g := scale) ?_ hφ.tendsto_atTop
  refine tendsto_atTop_mono (f := fun m : ℕ => 2^m) ?_ (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  intro m; unfold scale; omega

lemma regular (hφ : StrictMono φ) (hd : IsDyadic h) (hh : 0 < h) (hh' : h ≤ 1) :
    ∀ᶠ m in atTop, 1 ≤ levels h (φ m) ∧ levels h (φ m) ≤ scale (φ m) ∧
      3 * (ray (levels h (φ m)):ℝ) = levels h (φ m) := by
  filter_upwards [hφ.tendsto_atTop.eventually (levels_exact hd)] with m hm
  have hn : 0 < (scale (φ m):ℝ) := by unfold scale; positivity
  have hp : (0:ℝ) < levels h (φ m) := hm.1.symm ▸ (mul_pos hh hn)
  have hu : (levels h (φ m):ℝ) ≤ scale (φ m) := hm.1.le.trans (mul_le_of_le_one_left hn.le hh')
  exact ⟨Nat.succ_le_of_lt (by exact_mod_cast hp),by exact_mod_cast hu,hm.2⟩

def obs (w : T → Weights) (n L : ℕ) (rev : Bool) (q : T × Sample) :=
  best n L rev (w q.1) (scaledH n q.2)

omit [IsProbabilityMeasure μ] in
lemma obs_meas (hw : FairWeights μ w) (n L : ℕ) (rev : Bool) (i : ℤ) :
    Measurable (fun q => obs w n L rev q i) :=
  (best_read n L rev i).comp (((scaledH_meas n).comp measurable_snd).prodMk
    (hw.measurable.comp measurable_fst))

lemma moment (strip : LatticeStrip) (hw : FairWeights μ w) (p : ℝ) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ L : ℕ, 1 ≤ L → L ≤ n → 3 * (ray L : ℝ) = L →
      MemLp (fun q => obs w n L false q 0) 2 (μ.prod (law p)) ∧
      (∫ q, obs w n L false q 0 ^ 2 ∂μ.prod (law p)) ≤ K := by
  obtain ⟨a,D,C,ha,hD,hC,he⟩ := envelopes strip
  let M := 42 + |p|
  let R := max (4+C) (M+D+1+M^2/a)
  have hR : 0 < R := by unfold R; positivity
  refine ⟨(Supply.momentConst R 1 * 1)^2,?_⟩
  filter_upwards [linear_bound p] with n hlin
  intro L hL hn hr
  let Y := fun q => obs w n L false q 0
  have hm : AEStronglyMeasurable Y (μ.prod (law p)) := (obs_meas hw n L false 0).aestronglyMeasurable
  have tail (u : ℝ) (hu : 1 ≤ u) :
      μ.prod (law p) {q | ¬ |Y q| ≤ R * 1 * u ^ 1} ≤ ENNReal.ofReal (R * Real.exp (-u)) := by
    have s : μ.prod (law p) {q | ¬ Small n q.2 M u} ≤ ENNReal.ofReal (4 * Real.exp (-u)) :=
      (measurePreserving_snd.measure_preimage_le _).trans (hlin u hu)
    have g : μ.prod (law p) {q | ¬ Envelope a D u n L false (w q.1) 0} ≤
        ENNReal.ofReal (C * Real.exp (-u)) :=
      (measurePreserving_fst.measure_preimage_le _).trans (he hw hL hn hr false 0 u hu)
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add s g).trans ?_))
    · intro q hq
      by_contra hf
      simp only [mem_union,mem_ofPred_eq,not_or,not_not] at hf
      apply hq
      rw [mul_one,pow_one]
      exact (peak_zero ha hu hf.1 hf.2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have b := Supply.moment_of_tail hm hR one_pos tail
  have mem : MemLp Y 2 (μ.prod (law p)) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr (b.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨mem,?_⟩
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) mem] at b
  have t := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Supply.momentConst_pos hR 1).le zero_le_one)).mp b
  simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two,sq_abs,← one_div,
    ← Real.sqrt_eq_rpow] at t
  exact (Real.sqrt_le_iff.mp t).2

end TetrominoDeposition.Goe.Geo.Tilt
