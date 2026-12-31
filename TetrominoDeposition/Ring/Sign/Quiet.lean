/-
Le Chen. Without interaction every launch adds its area at one site. For T:ring-sign, the
equality case: Book, Chapter 13.
-/
module

public import TetrominoDeposition.Ring.Sign.Line

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Sign

open Graphical

/-- A mark that does not interact is one column that lands on its own site. -/
lemma quiet_mark : ∀ g : Mark, ¬ Cell.interacting g →
    footprint g = {0} ∧ readers g = {0} ∧ weight g 0 0 = ((piece g.1).card : ℤ) ∧
      Landing.width g = 1 := by
  unfold Cell.interacting
  decide

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
lemma quiet_launch (hM : 1 < M) {a : Letter M} (ha : ¬ Cell.interacting a.2) (h : Surface M)
    (x : ZMod M) :
    launch h a x = h x + if a.1 = x then ((piece a.2.1).card : ℝ) else 0 := by
  obtain ⟨hf, hr, hw, hs⟩ := quiet_mark a.2 ha
  have hj : (0:ℤ) ∈ footprint a.2 := by simp [hf]
  by_cases hx : a.1 = x
  · have e := on_foot (a := a) (by omega) hj h
    obtain ⟨c, hc, he⟩ := (Cell.real_row hj (fun c => h (a.1 + c))).1
    have hc0 : c = 0 := by
      have hc' : c ∈ readers a.2 := hc
      simpa [hr] using hc'
    subst hc0
    replace he := he.trans e.symm
    simp only [hw, Int.cast_zero, add_zero, Int.cast_natCast] at he
    simp only [hx, ite_true]
    rw [hx] at he
    exact he.symm
  · rw [off_foot a h x (fun j hj' => by
      have : j = 0 := by simpa [hf] using hj'
      simpa [this] using hx)]
    simp [hx]

variable {μ : Measure Mark} [IsProbabilityMeasure μ]

lemma quiet_ae (hq : μ {g | Cell.interacting g} = 0) :
    ∀ᵐ z ∂streamLaw M μ, ∀ i, ¬ Cell.interacting (z i).2 := by
  refine ae_all_iff.mpr fun k => ?_
  refine (((letters_iid M μ).2.2 k).ae_iff (p := fun a => ¬ Cell.interacting a.2)
    (measurable_of_countable _)).mpr (ae_iff_of_countable.mpr ?_)
  rintro ⟨x, g⟩ hg hi
  have h0 : μ {g} = 0 := measure_mono_null (singleton_subset_iff.mpr hi) hq
  exact hg (by rw [letterLaw, ← singleton_prod_singleton, Measure.prod_prod, h0, mul_zero])

/-- The mean height after n launches. -/
theorem quiet_mean (hM : 1 < M) (hq : μ {g | Cell.interacting g} = 0) (x : ZMod M) (n : ℕ) :
    ∫ z, height z n x ∂streamLaw M μ = n * (jarArea μ / M) := by
  let G : Letter M → ℝ := fun a => if a.1 = x then ((piece a.2.1).card : ℝ) else 0
  have h := letters_iid M μ
  have hG : ∫ a, G a ∂letterLaw M μ = jarArea μ / M := by
    have hu : (uniformOn (univ : Set (ZMod M))).real {x} = (M:ℝ)⁻¹ := by
      rw [measureReal_def, uniform_point, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have e (y : ZMod M) : ∫ g, G (y, g) ∂μ =
        ({x} : Set (ZMod M)).indicator (fun _ => jarArea μ) y := by
      by_cases hy : y = x
      · simp [G, hy, jarArea]
      · simp [G, hy]
    rw [letterLaw, integral_prod _ Integrable.of_finite]
    simp_rw [e]
    rw [integral_indicator_const _ (measurableSet_singleton x), hu, smul_eq_mul]
    ring
  have hs : ∀ᵐ z ∂streamLaw M μ, height z n x = ∑ i ∈ Finset.range n, G (z i) := by
    filter_upwards [quiet_ae hq] with z hz
    induction n with
    | zero => simp [height, run]
    | succ n ih =>
      have e : height z (n+1) = launch (height z n) (z n) := by
        simp [height, run, List.range_succ]
      rw [e, quiet_launch hM (hz n), ih, Finset.sum_range_succ]
  have iG (i : ℕ) : Integrable (fun z : Stream M => G (z i)) (streamLaw M μ) :=
    (h.2.2 i).integrable_comp (Integrable.of_finite : Integrable G (letterLaw M μ))
  have eG (i : ℕ) : ∫ z : Stream M, G (z i) ∂streamLaw M μ = jarArea μ / M := by
    rw [← hG]
    exact (h.2.2 i).integral_comp (measurable_of_countable G).aestronglyMeasurable
  rw [integral_congr_ae hs, integral_finsetSum _ fun i _ => iG i]
  simp only [eG, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem quiet_speed (ha : Admissible M μ) (hq : μ {g | Cell.interacting g} = 0) :
    siteSpeed M μ = jarArea μ := by
  have h := letters_iid M μ
  have hM : 1 < M := by have := ha.1; omega
  have ht := mean_of_l1 (fun n : ℕ => (prefix_integrable h n (fun p => p 0)).div_const (n:ℝ))
    (count_l1 ha h 0)
  simp only [integral_div, quiet_mean hM hq] at ht
  have hl : Tendsto (fun n : ℕ => (n:ℝ) * (jarArea μ / M) / n) atTop (𝓝 (jarArea μ / M)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  rw [siteSpeed_eq, tendsto_nhds_unique ht hl,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))]

theorem quiet_line {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Marks} {H : S → Time → Profile ℕ} (h : Inputs μ P N B)
    (hH : FlatLine P N B H) (hq : μ {g | Cell.interacting g} = 0) :
    Cell.lineSpeed P N B .output 0 = jarArea μ := by
  have hr (j : ℕ) (t : Time) : ringMean μ j t = jarArea μ * t := by
    have law : HasLaw (id : ℕ → ℕ) (poissonMeasure (((j+5 : ℕ) : ℝ≥0) * t))
        (poissonMeasure (((j+5 : ℕ) : ℝ≥0) * t)) := ⟨aemeasurable_id, Measure.map_id⟩
    have hm := poisson_mean measurable_id law
    simp only [id_eq] at hm
    have h0 : ((j+5 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [ringMean, quiet_mean (M := j+5) (by omega) hq]
    rw [integral_mul_const, hm]
    push_cast at h0 ⊢
    field_simp
  have hv := mean_of_l1 (fun t : Time => (line_int h hH t 0).div_const (t:ℝ)) (line_l1 h hH 0)
  simp only [integral_div] at hv
  refine tendsto_nhds_unique hv (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : Time)] with t t0
  have e : ∫ ω, (H ω t 0 : ℝ) ∂P = jarArea μ * t :=
    tendsto_nhds_unique (line_mean h hH t) (by simp only [hr]; exact tendsto_const_nhds)
  rw [e, mul_div_cancel_right₀ _ (NNReal.coe_ne_zero.mpr t0.ne')]

end TetrominoDeposition.Ring.Sign
