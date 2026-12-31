/-
Le Chen. T:sh-order. One array of rows serves every admissible input profile: the
cost of cutting the inputs, summed over the window. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Twin.Moments
public import TetrominoDeposition.Endgame.TripleFirstClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Twin

open Graphical Cell Endgame
open Ages (repin)
open Triple.FirstInterval (in_cut stay value_meas cost_meas count rate)

universe u

section Pointwise

variable {ρ v d : ℝ} {b : ℕ → ℝ} {m : ℕ} {j : ℤ}

/-- The cost of the cut of the input at distance n^d b(n)² from the output j. -/
def lost (ρ : ℝ) (b : ℕ → ℝ) (d : ℝ) (m : ℕ) (j : ℤ) : Pair → ℝ :=
  lossAt ρ id .start m j ((m : ℝ) ^ d * b m ^ 2)

/-- What the best offer within the fixed cut leaves out at the output j. -/
def gap (ρ v : ℝ) (b : ℕ → ℝ) (d : ℝ) (m : ℕ) (j : ℤ) (w : Pair) : ℝ :=
  run ρ w.2 full 0 w.1 m j -
    (Offers.best (Offers.cut b d m) (rowAt ρ v id 0 m j w.2) w.1 + m * v)

lemma abs_gap (hρ : ρ ∈ Icc (0 : ℝ) 1) {w : Pair} (hn : good w.2)
    (hj : j ∈ Gaussian.radius (Offers.window b d m)) :
    |gap ρ v b d m j w| ≤ |lost ρ b d m j w| := by
  have hr : (0 : ℝ) ≤ (m : ℝ) ^ d * b m ^ 2 := by positivity
  have hu : Offers.best (Offers.cut b d m) (rowAt ρ v id 0 m j w.2) w.1 + m * v ≤
      run ρ w.2 full 0 w.1 m j := by
    obtain ⟨i, _, q, hq, he⟩ :=
      offer_attain (v := v) hρ hn (show (0 : Time) ≤ m from bot_le) (stay hj) w.1
    have h := Gains.run_ge hρ hn hq w.1
    rw [← he, NNReal.coe_zero, sub_zero, NNReal.coe_natCast] at h
    exact h
  have hl : boxed ρ .start j ((m : ℝ) ^ d * b m ^ 2) w.2 full m w.1 ≤
      Offers.best (Offers.cut b d m) (rowAt ρ v id 0 m j w.2) w.1 + m * v := by
    obtain ⟨cs, i, q, hc, hi, he⟩ := ((slabPaths.2.1 ρ hρ _ hn full w.1 m j _ hr).1 .start).1.1
    obtain ⟨a, ha, hq⟩ := Gains.move_best hρ hn (show (0 : Time) ≤ m from bot_le) hc
    have h := offer_le (v := v) (in_cut hj hi) ha w.1
    rw [NNReal.coe_zero, sub_zero, NNReal.coe_natCast] at h
    rw [he]
    exact (add_le_add_right hq _).trans h
  unfold gap
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  exact (sub_le_sub_left hl _).trans (le_abs_self _)

def total (ρ : ℝ) (b : ℕ → ℝ) (d : ℝ) (m : ℕ) (w : Pair) : ℝ :=
  ∑ j ∈ Gaussian.radius (Offers.window b d m), |lost ρ b d m j w|

lemma gap_le (hρ : ρ ∈ Icc (0 : ℝ) 1) {w : Pair} (hn : good w.2)
    (hj : j ∈ Gaussian.radius (Offers.window b d m)) :
    |gap ρ v b d m j w| ≤ total ρ b d m w :=
  (abs_gap hρ hn hj).trans (Finset.single_le_sum (f := fun i => |lost ρ b d m i w|)
    (fun _ _ => abs_nonneg _) hj)

/-- The rows, the input and the actual pinned output. -/
def sample (ρ v : ℝ) (m : ℕ) (w : Pair) : (Offers.Rows × Profile ℝ) × Profile ℝ :=
  ((fun y => rowAt ρ v id 0 m y w.2, w.1), repin (run ρ w.2 full 0 w.1 m))

lemma cost_bound (hρ : ρ ∈ Icc (0 : ℝ) 1) {w : Pair} (hn : good w.2) :
    |Offers.cost (Offers.window b d m) (Offers.cut b d m) (sample ρ v m w)| ≤
      2 * total ρ b d m w := by
  let I := Gaussian.radius (Offers.window b d m)
  let F := fun j => repin (run ρ w.2 full 0 w.1 m) j -
    Offers.best (Offers.cut b d m) (rowAt ρ v id 0 m j w.2) w.1
  have hz : (0 : ℤ) ∈ I := Offers.zero_in _
  have hI : I.Nonempty := ⟨0, hz⟩
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' hI (fun i => |F (0 + i) - F 0|)
  change |I.sup' hI (fun i => |F (0 + i) - F 0|)| ≤ _
  have e : F j - F 0 = gap ρ v b d m j w - gap ρ v b d m 0 w := by
    simp only [F, gap, repin]
    ring
  rw [he, abs_abs, zero_add, e, two_mul]
  exact (abs_sub _ _).trans (add_le_add (gap_le hρ hn hj) (gap_le hρ hn hz))

lemma sample_fit (hρ : ρ ∈ Icc (0 : ℝ) 1) (m : ℕ) : Fit Prod.snd (sample ρ v m) :=
  (((rows_fit hρ m).pull (g' := (Prod.snd : Pair → Counts)) measurable_snd
    fun _ h => h).prodMk (.of_meas measurable_fst)).prodMk (pinned_fit hρ m)

end Pointwise

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {ρ v : ℝ} {b : ℝ → ℝ}
  {A C c t₀ d e K x : ℝ} {m : ℕ} {j : ℤ}

lemma sites_ae (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (β : ℕ → ℝ) (d : ℝ) (m : ℕ) :
    ∀ᵐ a ∂P.map (fun ω y => rowAt ρ v N 0 m y ω), ∀ j ∈ Gaussian.radius (Offers.window β d m),
      (Offers.sites (Offers.cut β d m) (a j)).Nonempty := by
  have h : ∀ᵐ a ∂P.map (fun ω y => rowAt ρ v N 0 m y ω), ∀ j, (a j j).1 = true := by
    refine ae_all_iff.mpr fun j => ?_
    have hm : Measurable (fun a : Offers.Rows => (a j j).1) :=
      ((measurable_pi_apply j).comp (measurable_pi_apply j)).fst
    refine (ae_map_iff (p := fun a : Offers.Rows => (a j j).1 = true)
      ((rows_fit (v := v) hρ m).ae hN) (hm (measurableSet_singleton true))).2 ?_
    exact (depth_and_good hN).2.mono fun ω hω => row_zero hρ hω m j
  exact h.mono fun _ ha j hj => ⟨j, Finset.mem_filter.mpr ⟨stay hj, ha j⟩⟩

/-- The rows and the input are independent. -/
lemma pair_law (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    (μ.prod P).map (fun w => (sample ρ v m (w.1, N w.2)).1) =
      (P.map fun ω y => rowAt ρ v N 0 m y ω).prod μ := by
  have a := (rows_fit (v := v) hρ m).ae hN
  have h := Measure.map_prod_map_of_aemeasurable μ P
    (aemeasurable_id : AEMeasurable (id : Profile ℝ → Profile ℝ) μ) a
  rw [Measure.map_id] at h
  have s := congrArg (Measure.map Prod.swap) h
  rw [Measure.prod_swap] at s
  refine Eq.trans ?_ s.symm
  have g : AEMeasurable (Prod.map id fun ω y => rowAt ρ v id 0 m y (N ω)) (μ.prod P) :=
    (measurable_fst.aemeasurable).prodMk
      (a.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable g]
  rfl

lemma best_integrable (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hj : j ∈ Gaussian.radius (Offers.window (fun n : ℕ => b n) d m))
    (hx : Integrable (fun X => X j) μ) (hg : Integrable (gainAt ρ v N m j) (μ.prod P))
    (hl : Integrable (fun w => lost ρ (fun n : ℕ => b n) d m j (w.1, N w.2)) (μ.prod P)) :
    Integrable (fun w : Offers.Rows × Profile ℝ =>
      Offers.best (Offers.cut (fun n : ℕ => b n) d m) (w.1 j) w.2)
        ((P.map fun ω y => rowAt ρ v N 0 m y ω).prod μ) := by
  let β := fun n : ℕ => b n
  let f : Offers.Rows × Profile ℝ → ℝ := fun w => Offers.best (Offers.cut β d m) (w.1 j) w.2
  have hm : Measurable f := value_meas (Offers.cut β d m) j
  have hp : AEMeasurable (fun w : Profile ℝ × Ω => (sample ρ v m (w.1, N w.2)).1) (μ.prod P) :=
    ((sample_fit hρ m).comp measurable_fst).pair_ae hN
  have hv : Integrable (fun w : Profile ℝ × Ω => gainAt ρ v N m j w + w.1 j) (μ.prod P) :=
    hg.add (hx.comp_fst P)
  have e (w : Profile ℝ × Ω) : gap ρ v β d m j (w.1, N w.2) =
      gainAt ρ v N m j w + w.1 j - f (sample ρ v m (w.1, N w.2)).1 := by
    simp only [gap, gainAt, Gains.gain_eq, f, sample, NNReal.coe_natCast]
    ring
  have hi : Integrable (fun w : Profile ℝ × Ω => gap ρ v β d m j (w.1, N w.2)) (μ.prod P) := by
    refine hl.abs.mono' ?_ ?_
    · exact (hv.aestronglyMeasurable.sub
        (hm.comp_aemeasurable hp).aestronglyMeasurable).congr (.of_forall fun w => (e w).symm)
    · filter_upwards [Gains.good_ae hN μ] with w h
      exact abs_gap hρ (w := (w.1, N w.2)) h hj
  rw [← pair_law hN hρ m]
  refine (integrable_map_measure hm.aestronglyMeasurable hp).mpr ?_
  refine (hv.sub hi).congr (.of_forall fun w => ?_)
  simp only [Pi.sub_apply, e, Function.comp]
  ring

/-- The estimate E:tt-gaussian of the first slab, for a law with finite means. -/
theorem first (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hT : SlabTails ρ v b C c t₀ P N)
    (hb : SlabScale b A t₀) (hx : ∀ j : ℤ, Integrable (fun X => X j) μ)
    (hg : GainMoments.{u} ρ v b C c t₀ μ) (hc : ConfinedPaths.{u} ρ v b C c t₀ μ)
    (hd : 0 < d) (he : 0 < e) :
    Offers.First (fun n : ℕ => b n) d e (fun n => P.map fun ω y => rowAt ρ v N 0 n y ω) μ
      fun n => (μ.prod P).map fun w => repin (run ρ (N w.2) full 0 w.1 n) := by
  let β := fun n : ℕ => b n
  obtain ⟨K₁, t₁, -, hk₁⟩ := hg 1 le_rfl
  obtain ⟨K, t₂, hK, hk⟩ := hc 1 d 1 (e + d + 2) zero_lt_one hd le_rfl (by positivity)
  refine ⟨6 * K, by positivity, ?_⟩
  filter_upwards [cast_ge t₀, cast_ge t₁, cast_ge t₂, eventually_ge_atTop 1] with n h₀ h₁ h₂ hn
  obtain ⟨hb1, hb2, -, -⟩ := hb n h₀
  have h (j : ℤ) : Moment (μ.prod P) (fun w => lost ρ β d n j (w.1, N w.2)) 1 K
      ((n : ℝ) ^ (-(e + d + 2))) :=
    (hk Ω P N hN hT n h₂ n (early n) j ((n : ℝ) ^ d) (by rw [one_mul]) .start).2
  have hh (j : ℤ) := Triple.Separation.moment_one (h j)
  let I := Gaussian.radius (Offers.window β d n)
  let k := Offers.cost (Offers.window β d n) (Offers.cut β d n)
  have mk : Measurable k := cost_meas (Offers.window β d n) (Offers.cut β d n)
  have hs : AEMeasurable (fun w : Profile ℝ × Ω => sample ρ v n (w.1, N w.2)) (μ.prod P) :=
    (sample_fit hρ n).pair_ae hN
  have ht : Integrable (fun w : Profile ℝ × Ω => total ρ β d n (w.1, N w.2)) (μ.prod P) :=
    integrable_finsetSum I fun j _ => (hh j).abs
  have hsum : (∫ w, total ρ β d n (w.1, N w.2) ∂μ.prod P) ≤
      (I.card : ℝ) * (K * (n : ℝ) ^ (-(e + d + 2))) := by
    unfold total
    rw [integral_finsetSum I fun j _ => (hh j).abs]
    refine (Finset.sum_le_sum fun j _ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    simpa only [Real.rpow_one] using (h j).2.2
  have hle : ∀ᵐ w ∂μ.prod P, |k (sample ρ v n (w.1, N w.2))| ≤ 2 * total ρ β d n (w.1, N w.2) :=
    (Gains.good_ae hN μ).mono fun w hw => cost_bound hρ (w := (w.1, N w.2)) hw
  have hi : Integrable (fun w : Profile ℝ × Ω => k (sample ρ v n (w.1, N w.2))) (μ.prod P) :=
    (ht.const_mul 2).mono' (mk.comp_aemeasurable hs).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hle)
  refine ⟨sites_ae hN hρ β d n, fun j _ => ?_, (μ.prod P).map fun w => sample ρ v n (w.1, N w.2),
    (Measure.isProbabilityMeasure_map_iff hs).mpr inferInstance, ?_, ?_, ?_, ?_⟩
  · exact best_integrable hN hρ (by assumption) (hx j)
      (Triple.Separation.moment_one (hk₁ Ω P N hN hT n h₁ n (early n) j)) (hh j)
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hs]
    exact pair_law hN hρ n
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hs]
    rfl
  · exact (integrable_map_measure mk.aestronglyMeasurable hs).mpr hi
  · refine (integral_map hs mk.aestronglyMeasurable).trans_le ?_
    refine (integral_mono_ae hi (ht.const_mul 2) (hle.mono fun _ h =>
      (le_abs_self _).trans h)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans
      (rate (b := β) (by exact_mod_cast hn) hd hb1 hb2 hK)

end TetrominoDeposition.Sh.Twin
