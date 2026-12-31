/-
Le Chen. Convergence of passage along the dyadic ceiling grid on good clocks.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.TimeGrid

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell
open TetrominoDeposition.Cell TetrominoDeposition.Speed.AffineTails

noncomputable def gridRaw (m : ℕ) (r : ℝ) : ℝ := ((⌈r * (2:ℝ) ^ m⌉ : ℤ) : ℝ) / (2:ℝ) ^ m

noncomputable def gridTime (m : ℕ) (r : ℝ) : Time := Real.toNNReal (gridRaw m r)

lemma gridRaw_nonneg {m : ℕ} {r : ℝ} (hr : 0 ≤ r) : 0 ≤ gridRaw m r := by
  unfold gridRaw
  have hk0 : (0 : ℤ) ≤ ⌈r * (2:ℝ) ^ m⌉ := by
    have h0 : (0 : ℝ) ≤ ((⌈r * (2:ℝ) ^ m⌉ : ℤ) : ℝ) :=
      le_trans (by positivity : (0:ℝ) ≤ r * (2:ℝ) ^ m) (Int.le_ceil _)
    exact_mod_cast h0
  exact div_nonneg (by exact_mod_cast hk0) (by positivity)

lemma gridRaw_bounds {m : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    r ≤ gridRaw m r ∧ gridRaw m r < r + 1 / (2:ℝ) ^ m := by
  have hmpos : (0 : ℝ) < (2:ℝ) ^ m := by positivity
  have h1 := Int.le_ceil (r * (2:ℝ) ^ m)
  have h2 := Int.ceil_lt_add_one (r * (2:ℝ) ^ m)
  unfold gridRaw
  constructor
  · rw [le_div_iff₀ hmpos]
    nlinarith
  · rw [div_lt_iff₀ hmpos]
    have heq : (r + 1 / (2:ℝ) ^ m) * (2:ℝ) ^ m = r * (2:ℝ) ^ m + 1 := by
      field_simp
    rw [heq]
    linarith [h2]

lemma gridRaw_meas (m : ℕ) : Measurable (gridRaw m) := by
  have hc : Measurable (fun r : ℝ => ⌈r * (2:ℝ) ^ m⌉) := by
    apply measurable_int_of_levels
    intro k
    have hmpos : (0 : ℝ) < (2:ℝ) ^ m := by positivity
    have heq : {r : ℝ | ⌈r * (2:ℝ) ^ m⌉ = k} =
        Set.Ioc (((k : ℝ) - 1) / (2:ℝ) ^ m) ((k : ℝ) / (2:ℝ) ^ m) := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
      rw [Int.ceil_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(div_lt_iff₀ hmpos).mpr (by nlinarith), (le_div_iff₀ hmpos).mpr (by nlinarith)⟩
      · rintro ⟨h1, h2⟩
        have h1' := (div_lt_iff₀ hmpos).mp h1
        have h2' := (le_div_iff₀ hmpos).mp h2
        exact ⟨by nlinarith, by nlinarith⟩
    rw [heq]
    exact measurableSet_Ioc
  have hcast : Measurable (fun r : ℝ => ((⌈r * (2:ℝ) ^ m⌉ : ℤ) : ℝ)) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp hc
  exact hcast.div_const _

lemma gridTime_meas (m : ℕ) : Measurable (gridTime m) :=
  continuous_real_toNNReal.measurable.comp (gridRaw_meas m)

lemma gridRaw_tendsto {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun m : ℕ => gridRaw m r) atTop (nhds r) := by
  have hpow : Tendsto (fun m : ℕ => (1 / (2:ℝ) ^ m)) atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa [div_pow] using h
  have hge (m : ℕ) : 0 ≤ gridRaw m r - r := sub_nonneg.mpr (gridRaw_bounds (m := m) hr).1
  have hle (m : ℕ) : gridRaw m r - r ≤ 1 / (2:ℝ) ^ m := by
    have h := (gridRaw_bounds (m := m) hr).2
    linarith
  have hsub : Tendsto (fun m : ℕ => gridRaw m r - r) atTop (nhds 0) :=
    squeeze_zero hge hle hpow
  simpa using hsub.add_const r

lemma finset_gap (Sfin : Finset ℝ) (r : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Sfin, r < x → r + δ ≤ x := by
  classical
  refine Finset.induction_on Sfin ?base ?step
  · exact ⟨1, by norm_num, by intro x hx; simp at hx⟩
  · intro a s ha ih
    obtain ⟨δ0, hδ0, hgap⟩ := ih
    by_cases har : r < a
    · refine ⟨min δ0 (a - r), lt_min hδ0 (sub_pos.mpr har), ?_⟩
      intro x' hx hrx
      rcases Finset.mem_insert.mp hx with heq | hxs
      · subst x'
        have hm := min_le_right δ0 (a - r)
        linarith
      · have h1 := hgap x' hxs hrx
        have hm := min_le_left δ0 (a - r)
        linarith
    · refine ⟨δ0, hδ0, ?_⟩
      intro x' hx hrx
      rcases Finset.mem_insert.mp hx with heq | hxs
      · subst x'
        linarith
      · exact hgap x' hxs hrx

lemma passage_left_grid_ev {n : Counts} {b : Bits} {r : ℝ} (tEnd : Time) (x y : ℤ)
    (hn : good n) (hr0 : 0 < r) (hrT : r < (tEnd : ℝ)) :
    ∀ᶠ m : ℕ in atTop,
      passage n (Cell.marks b) (Real.toNNReal r) tEnd x y =
        passage n (Cell.marks b) (gridTime m r) tEnd x y := by
  let Sfin : Finset ℝ := (ringTimesSet_finite (n := n) (t := tEnd) (J := ({y} : Finset ℤ)) hn.1).toFinset
  obtain ⟨δ0, hδ0, hgap⟩ := finset_gap Sfin r
  let δ := min δ0 ((tEnd : ℝ) - r)
  have hδpos : 0 < δ := lt_min hδ0 (sub_pos.mpr hrT)
  have hδle : δ ≤ (tEnd : ℝ) - r := min_le_right _ _
  have hδgap0 : δ ≤ δ0 := min_le_left _ _
  have hraw_t : Tendsto (fun m : ℕ => gridRaw m r) atTop (nhds r) := gridRaw_tendsto hr0.le
  have hev : ∀ᶠ m : ℕ in atTop, gridRaw m r < r + δ :=
    hraw_t.eventually (Iio_mem_nhds (by linarith : r < r + δ))
  filter_upwards [hev] with m hm
  have hu12 : r ≤ gridRaw m r := (gridRaw_bounds hr0.le).1
  have hu2t : gridRaw m r ≤ (tEnd : ℝ) := by linarith
  have hno : ∀ r' ∈ ringTimesSet n tEnd ({y} : Finset ℤ), ¬ (r < r' ∧ r' ≤ gridRaw m r) := by
    intro r' hr' hbad
    have hmem : r' ∈ Sfin := by simpa [Sfin] using hr'
    have hge := hgap r' hmem (by linarith [hbad.1])
    linarith [hbad.2]
  have heq := passage_eq_all_of_no_ring_good (n := n) (b := Cell.marks b) (t := tEnd) (J := {y})
    (u1 := r) (u2 := gridRaw m r) hn hr0.le hu12 hu2t hno x y (Finset.mem_singleton_self y)
  exact heq

lemma passage_right_grid_ev {n : Counts} {b : Bits} {r : ℝ} (a : Time) (sBound : Time) (x y : ℤ)
    (hn : good n) (hr0 : 0 ≤ r) (ha : a ≤ Real.toNNReal r) (hrS : r < (sBound : ℝ)) :
    ∀ᶠ m : ℕ in atTop,
      passage n (Cell.marks b) a (gridTime m r) x y =
        passage n (Cell.marks b) a (Real.toNNReal r) x y := by
  let Sfin : Finset ℝ := (ringTimesSet_finite (n := n) (t := sBound) (J := ({y} : Finset ℤ)) hn.1).toFinset
  obtain ⟨δ0, hδ0, hgap⟩ := finset_gap Sfin r
  let δ := min δ0 ((sBound : ℝ) - r)
  have hδpos : 0 < δ := lt_min hδ0 (sub_pos.mpr hrS)
  have hδle : δ ≤ (sBound : ℝ) - r := min_le_right _ _
  have hδgap0 : δ ≤ δ0 := min_le_left _ _
  have hraw_t : Tendsto (fun m : ℕ => gridRaw m r) atTop (nhds r) := gridRaw_tendsto hr0
  have hev : ∀ᶠ m : ℕ in atTop, gridRaw m r < r + δ :=
    hraw_t.eventually (Iio_mem_nhds (by linarith : r < r + δ))
  filter_upwards [hev] with m hm
  have hleR : gridRaw m r ≤ (sBound : ℝ) := by linarith
  have ht12 : Real.toNNReal r ≤ gridTime m r := by
    apply Real.toNNReal_le_toNNReal
    exact (gridRaw_bounds hr0).1
  have ht2s : gridTime m r ≤ sBound := by
    apply (NNReal.coe_le_coe).mp
    show ((Real.toNNReal (gridRaw m r) : Time) : ℝ) ≤ (sBound : ℝ)
    rw [Real.coe_toNNReal _ (gridRaw_nonneg hr0)]
    exact hleR
  have hno : ∀ r' ∈ ringTimesSet n sBound ({y} : Finset ℤ), ¬ (((Real.toNNReal r : Time) : ℝ) < r' ∧ r' ≤ ((gridTime m r : Time) : ℝ)) := by
    intro r' hr' hbad
    have hr1 : ((Real.toNNReal r : Time) : ℝ) = r := Real.coe_toNNReal r hr0
    have hr2 : ((gridTime m r : Time) : ℝ) = gridRaw m r := by
      show ((Real.toNNReal (gridRaw m r) : Time) : ℝ) = gridRaw m r
      exact Real.coe_toNNReal _ (gridRaw_nonneg hr0)
    rw [hr1, hr2] at hbad
    have hmem : r' ∈ Sfin := by simpa [Sfin] using hr'
    have hge := hgap r' hmem (by linarith [hbad.1])
    linarith [hbad.2]
  have heq := passage_eq_right_end_good (n := n) (b := Cell.marks b) (s := sBound)
    (t1 := Real.toNNReal r) (t2 := gridTime m r) (a := a) (J := {y})
    hn ha ht12 ht2s hno x y (Finset.mem_singleton_self y)
  exact heq.symm

end TetrominoDeposition.Exchange.PriceTable
