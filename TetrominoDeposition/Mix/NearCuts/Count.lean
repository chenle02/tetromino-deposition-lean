/-
Le Chen. L:mix-cuts. No pair of close, near maximal paths passes the
early times, and the number of all such pairs has moments below any power. The first is the
case of one good radius against the gap of the lists. For the second each pair is charged to a
centre with the evidence of the conditional count and a passed test, at one of the dyadic
radii. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearCuts.Radii
public import TetrominoDeposition.Mix.NearCuts.Met
public import TetrominoDeposition.Mix.NearCuts.Sizes
public import TetrominoDeposition.Mix.NearCuts.Total
public import TetrominoDeposition.Exchange.CutsShift
public import TetrominoDeposition.Exchange.CutsPower
public import TetrominoDeposition.Exchange.CutsSum
public import TetrominoDeposition.Shells.ClockLaw.Closure

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Mix.NearCuts

open Ages (Diagram)
open Shells Shells.Count Exchange Exchange.Moments Exchange.Early
open Shells.Variables (Scales indices radius)
open Cell (AxisZ)
open Graphical (Time)

/-! ### One size -/

lemma radii_pos {d e : ℝ} (hd : 0 ≤ d) (hde : d < e) :
    ∀ᶠ n : ℕ in atTop, 0 < (indices d e (n : ℝ)).card := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h0 : 0 < e - d := by linarith
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 * Real.log 2 / (e - d)),eventually_ge_atTop 1] with n h1 h3
  have h4 := card_lower (e := e) (n := (n : ℝ)) (by exact_mod_cast h3) hd
  change 2 * Real.log 2 / (e - d) ≤ Real.log n at h1
  rw [div_le_iff₀ h0] at h1
  have h5 : 2 ≤ (e - d) * (Real.log n / Real.log 2) := by
    rw [← mul_div_assoc,le_div_iff₀ h2]; linarith
  have h6 : (0 : ℝ) < (indices d e (n : ℝ)).card := by linarith
  exact_mod_cast h6

open scoped Classical in
lemma few_none {I : Finset ℕ} {m : ℕ} {A : ℕ → Prop} (hm : 0 < m) (h : ∀ j ∈ I, ¬ A j) :
    Few I m A := by
  unfold Few
  refine lt_of_le_of_lt (Finset.card_le_card (t := ∅) fun j hj => ?_) (by simpa using hm)
  exact absurd (Finset.mem_filter.mp hj).2 (h j (Finset.mem_filter.mp hj).1)

/-- All starts are seen from the origins of the box. -/
lemma sites_range {l : Ordered.Offers} {T M : ℝ} (hl : StartsIn T l) (hM : 63 * T ≤ M) {x : ℤ}
    (hx : |(x : ℝ)| ≤ 62 * T) (j : Bool) (k : Fin ((lists l).size j)) :
    |(((lists l).site j k - x : ℤ) : ℝ)| ≤ M := by
  have h (z : ℤ) (hz : |(z : ℝ)| ≤ T) : |((z - x : ℤ) : ℝ)| ≤ M := by
    push_cast
    exact (abs_sub _ _).trans (by linarith)
  cases j
  · exact h _ (hl.2 k).2
  · exact h _ hl.1

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma slack_le {hor : ℕ → ℝ} {n : ℕ} {D B : ℝ} (h : Real.log (2 + X.α * hor n) ^ D ≤ B) :
    stickySlack X.α hor n D ≤ B / X.d :=
  div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

lemma film_prob : IsProbabilityMeasure (filmLaw X) := by
  rw [film_law]
  have := (Measure.isProbabilityMeasure_map_iff (μ := X.law)
    (Cell.stored_meas X.clocks).aemeasurable).mpr inferInstance
  infer_instance

/-- A cell is at most as long as each radius. -/
lemma cell_short {r : ℝ} (hr : 1 ≤ r) (i : ℤ) :
    (X.α : ℝ)⁻¹ * ((i : ℝ) + 1) ≤ (i : ℝ) / X.α + r / X.α := by
  rw [inv_mul_eq_div,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) X.pos.le

end OneDiagram

lemma box_card {n : ℕ} {C₀ T a m : ℝ} (hn : (250 : ℝ) ≤ n) (hT : 1 ≤ T) (hTn : T ≤ (n : ℝ) ^ C₀)
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hmT : m ≤ T) :
    ((pairBox a m (62 * T)).card : ℝ) ≤ (n : ℝ) ^ (2 * C₀ + 1) := by
  have n0 : (0 : ℝ) < n := by linarith
  refine (pairBox_card ha hm (by linarith)).trans ?_
  calc (m + 1) * (2 * (62 * T) + 1) ≤ (2 * T) * (125 * T) := by gcongr <;> linarith
    _ = 250 * (T * T) := by ring
    _ ≤ n * ((n : ℝ) ^ C₀ * (n : ℝ) ^ C₀) := by gcongr
    _ = _ := by
      rw [two_mul,Real.rpow_add n0,Real.rpow_add n0,Real.rpow_one]; ring

/-! ### The early times -/

/-- **L:mix-cuts**, second part. -/
theorem early_count (hs : UniformScale.{v}) (hS : UniformShell.{v}) (hN : UniformShellCount.{v})
    (hR : UniformGoodRadius.{v}) {a b R t₀ : ℝ} (hr : PowerRatioWith.{v} a b R t₀) {C₀ : ℝ}
    (hC : 2 ≤ C₀) {ε J c₀ D : ℝ} (hε : 0 < ε) (hJ : 0 < J) (hc : 0 < c₀) (hD : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      AtLists.{v} C₀ c₀ (min (gapPower a b / 4) (gapPower a b * ε / 2)) n fun _ _ X _ n s =>
        X.law {ω | ∃ q : ℤ × ℤ, (q, ω) ∈ s.counted D ∧ (q.1 : ℝ) ≤ (n : ℝ) ^ (1 - ε)} ≤
          ENNReal.ofReal ((n : ℝ) ^ (-J)) := by
  set u := min ε (1/2) with hud
  have hu : 0 < u := lt_min hε (by norm_num)
  have hu1 : u ≤ ε := min_le_left _ _
  have hu2 : u ≤ 1/2 := min_le_right _ _
  obtain ⟨hη,hηa,-⟩ := gap_pos hr
  obtain ⟨t₁,ht₁,hsc,ho⟩ := near_origin hS hN hR (ξ := 1 - 3 * u / 4) (e := 1 - u / 2)
    (P := C₀ + 1) (by linarith) (by linarith) (by linarith)
  obtain ⟨L₁,L₂,L₃,n₁,p1,p2,p3,hn₁,ho⟩ := ho (J + 1 + (2 * C₀ + 1)) (by linarith)
  filter_upwards [caps_room hs (C₀ := C₀) (D := D) (ξ := 1 - 3 * u / 4) (max t₀ t₁) (by linarith)
    (by linarith) (by linarith),gap_room hr hu hc (L := 2 * L₁),
    starts_room hs hr (C₀ := C₀) (by linarith),exp_room (J + 1),
    radii_pos (d := 1 - 3 * u / 4) (e := 1 - u / 2) (by linarith) (by linarith),
    eventually_ge_atTop (max ⌈n₁⌉₊ 250)] with n hcap hgap hroom hexp hcard hn
  intro S _ X hor good hG h1 h2 A hA g hg l hl
  have hnn : n₁ ≤ n := (Nat.le_ceil n₁).trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have n250 : (250 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have n1 : (1 : ℝ) ≤ n := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have hα := X.pos
  have hT1 : 1 ≤ X.α * hor n := n1.trans h1
  have h0 : 0 ≤ hor n := (pos_of_mul_pos_right (by linarith) hα.le).le
  have hst : StartsIn (X.α * hor n) l :=
    lists_start hl ((hroom S X A hA g ⟨hg.1,hg.2.trans (min_le_left _ _)⟩).trans h1) (by linarith)
  obtain ⟨A',hA'⟩ := hsc S X
  set T : Time := (hor n).toNNReal with hTd
  have hTe : (T : ℝ) = hor n := Real.coe_toNNReal _ h0
  set N := X.α * hor n with hNd
  have hTN : (T : ℝ) = N / X.α := by rw [hTe,hNd,mul_div_cancel_left₀ _ hα.ne']
  have hNP : 63 * N ≤ (n : ℝ) ^ (C₀ + 1) := by
    rw [Real.rpow_add n0,Real.rpow_one]
    nlinarith
  have hgu : g ≤ a * u / 2 := by
    have e1 := hg.2.trans (min_le_left _ _)
    have e2 := hg.2.trans (min_le_right _ _)
    have : g ≤ gapPower a b * u / 2 := by
      rcases min_cases ε (1/2 : ℝ) with ⟨e,-⟩ | ⟨e,-⟩ <;> rw [hud,e] <;> linarith
    nlinarith
  obtain ⟨Φ,hΦ,hΦa⟩ := shifted X.clocks T
  rw [← film_law] at hΦ
  choose H hHm hH using fun q : ℤ × ℤ => metIn_reads T (stickySlack X.α hor n D)
    (stickySites X.α hor n D) ((X.α : ℝ)⁻¹ * q.1) ((X.α : ℝ)⁻¹ * (q.1 + 1)) q.2 (lists l)
  set O := pairBox 0 ((n : ℝ) ^ (1 - ε)) (62 * N) with hOd
  have hmn : (n : ℝ) ^ (1 - ε) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le n1 (show 1 - ε ≤ 1 by linarith)
  have hOc : (O.card : ℝ) ≤ (n : ℝ) ^ (2 * C₀ + 1) :=
    box_card n250 hT1 h2 le_rfl (by positivity) (hmn.trans h1)
  -- no origin of the box has a good radius
  have hF (q : ℤ × ℤ) (hq : q ∈ O) :
      filmLaw X (H q) ≤ ENNReal.ofReal (1 * (n : ℝ) ^ (-(J + 1 + (2 * C₀ + 1)))) := by
    rw [one_mul]
    obtain ⟨⟨q0,q1⟩,q2⟩ := mem_pairBox.mp hq
    refine ho S X A' hA' n hnn ((q.1 : ℝ) / X.α) q.2 (H q) (hHm q) fun Y' hY' hreg Y hrel => ?_
    have hm := (hH q Y' hreg).mp hY'
    rw [inv_mul_eq_div] at hm
    refine few_none (by omega) fun j hj hnear => ?_
    obtain ⟨r1,r2⟩ := index_radius n1 (by linarith) hj
    have r3 : 1 ≤ radius j := one_le_pow₀ one_le_two
    have r4 : radius j ≤ n := r2.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le n1 (show 1 - u / 2 ≤ 1 by linarith))
    obtain ⟨c1,-,c2⟩ := hcap N h1 h2 _ r1
    have hAj := hA' (radius j) ((le_max_right _ _).trans c1)
    obtain ⟨c3,-⟩ := c2 S X _ hAj
    have c4 := hAj.1
    have hstart := starts_at hnear hrel hm (cell_short X r3 q.1) (by positivity)
      (by positivity) (by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hα.le
        have : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - 3 * u / 4) :=
          Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
        linarith) (by rw [hTN]; exact div_le_div_of_nonneg_right (r4.trans h1) hα.le)
      (by rw [hTN]; exact div_le_div_of_nonneg_right (by linarith) hα.le)
      (sites_range hst hNP q2) (slack_le X c3) (c3.trans (by nlinarith))
    obtain ⟨k,hk⟩ := hstart false
    obtain ⟨k',hk'⟩ := hstart true
    change |(l.site k : ℝ) - q.2| ≤ _ at hk
    change |(l.j : ℝ) - q.2| ≤ _ at hk'
    have e1 := hgap S X (radius j) _ A g ((le_max_left _ _).trans c1) r2 hAj hA hgu
    have e2 := (hl.2 k).2.1
    linarith [(abs_le.mp hk).1,(abs_le.mp hk').2]
  -- the event
  set s := (stickyFamily X hor good).sample n l with hsd
  set E : Set S := {ω | ∃ q : ℤ × ℤ, (q, ω) ∈ s.counted D ∧ (q.1 : ℝ) ≤ (n : ℝ) ^ (1 - ε)}
  set E₂ : Set S := {ω | 31 * (N + N) < PriceSample.reachVal (X.N ω) (X.B ω) T (hor n) l}
  have hE₂ : X.law E₂ ≤ ENNReal.ofReal ((n : ℝ) ^ (-(J + 1))) :=
    (reach_tail X hT1 hst (by linarith)).trans (ENNReal.ofReal_le_ofReal
      (le_trans (by gcongr 300 * Real.exp ?_; linarith) hexp))
  have hsub : ({w | w.2 ∈ E} : Set (S × S)) ≤ᵐ[X.law.prod X.law]
      ({w | w.2 ∈ E₂} ∪ ⋃ q ∈ O, Φ ⁻¹' H q : Set (S × S)) := by
    filter_upwards [hΦa] with w hw
    rintro ⟨q,hq,hq1⟩
    by_cases hw2 : w.2 ∈ E₂
    · exact .inl hw2
    obtain ⟨hg0,hc0⟩ := (counted_iff X h0).1 hq
    have g1 := hG.2.2.1 _ hg0
    have g2 := site_reached g1 hc0
    rw [hTe] at g2
    have g3 : PriceSample.reachVal (X.N w.2) (X.B w.2) T (hor n) l ≤ 31 * (N + N) := not_lt.1 hw2
    refine .inr (mem_iUnion₂.2 ⟨q,mem_pairBox.mpr ⟨⟨?_,hq1⟩,by linarith⟩,?_⟩)
    · exact_mod_cast (cell_time (inv_pos.2 hα) hc0).1
    · exact (hH q _ hw.1).mpr (counted_in g1 hw.2.1 hw.2.2 hc0)
  rw [← second_le (P := X.law) E]
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ((add_le_add
    ((second_le (P := X.law) E₂).trans_le hE₂) (union_rare hΦ O H n0 hOc hF)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (n : ℝ) ^ (-J) = n * (n : ℝ) ^ (-(J + 1)) := by
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add n0]; congr 1; ring
  have : 0 < (n : ℝ) ^ (-(J + 1)) := by positivity
  rw [e]
  nlinarith

end TetrominoDeposition.Mix.NearCuts
