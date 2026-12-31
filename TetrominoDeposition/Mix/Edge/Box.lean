/-
Le Chen. The edge, module 4: L:power-edge-box, E:power-edge-box.
The length ρ α t of the interval is read on the sticky clock, and the fraction cancels in
the length of the lists of centres.
-/
module

public import TetrominoDeposition.Mix.Edge.Both

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Nat Topology

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

variable {α : unitInterval} {P : Measure Film} [IsProbabilityMeasure P]

/-- The negative part at one site, clipped at c: its mean is at most 1/c. -/
lemma neg_part {ε K T : ℝ} (E : Triple α P ε K T) {t : Time} (h1 : 1 ≤ (α : ℝ) * t)
    (hT : (α : ℝ) * t ≤ T) (a : ℤ) {c : ℝ} (hc1 : 1 ≤ c) :
    Integrable (fun ω => max ((t * v0 P - flat frames flags t a ω) / Mu α K t - c) 0) P ∧
    ∫ ω, max ((t * v0 P - flat frames flags t a ω) / Mu α K t - c) 0 ∂P ≤ 1 / c := by
  set M := Mu α K t
  have hM : 0 < M := E.scale_pos (by linarith)
  have hc0 : 0 < c := by linarith
  set Y : Film → ℝ := fun ω => max (t * v0 P - flat frames flags t a ω) 0 with hYdef
  have hYp : Integrable (fun ω => |Y ω| ^ pe) P := by
    refine (flat_pow_int E.clocks E.pos t a).mono' ((continuous_abs.measurable.comp_aemeasurable
      (((flat_aemeas E.clocks t a).const_sub _).max aemeasurable_const)).pow_const
        pe).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ pe
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)
  set Φ : ℝ → ℝ := fun x => |max (-x) 0| ^ pe with hΦdef
  have hΦ : Measurable Φ :=
    ((continuous_abs.comp (continuous_neg.max continuous_const)).pow pe).measurable
  have hA : ∀ b : ℤ, (fun ω => Φ (Jmax t (t * v0 P) 0 b (early t ω))) =ᵐ[P]
      fun ω => |max (t * v0 P - flat frames flags t b ω) 0| ^ pe := by
    intro b
    filter_upwards [film_ready E.clocks] with ω hr
    rw [Jmax_early hr (tape_eq ω), sup'_icc_zero]
    simp only [Φ, neg_sub]
  have e := integral_fam E.clocks (MeasurePreserving.id P) (Fm := Jmax t (t * v0 P) 0)
      (fun b => Jmax_meas t _ 0 b)
    (fun f hf k b => Jmax_roll hf t _ 0 k b) hΦ 0 a 0
  simp only [excerpt_zero, id] at e
  have hmom0 : ∫ ω, |Ys P t ω| ^ pe ∂P ≤ M ^ pe := (E.sizes t h1 hT).2
  have hmom : ∫ ω, |Y ω| ^ pe ∂P ≤ M ^ pe := by
    calc ∫ ω, |Y ω| ^ pe ∂P = ∫ ω, Φ (Jmax t (t * v0 P) 0 a (early t ω)) ∂P :=
          integral_congr_ae (hA a).symm
      _ = ∫ ω, Φ (Jmax t (t * v0 P) 0 0 (early t ω)) ∂P := e
      _ = ∫ ω, |Ys P t ω| ^ pe ∂P := integral_congr_ae (hA 0)
      _ ≤ M ^ pe := hmom0
  have hbd : ∀ ω, max ((t * v0 P - flat frames flags t a ω) / M - c) 0 ≤ |Y ω| ^ pe / M ^ pe / c ^
      79 := by
    intro ω
    have hY0 : 0 ≤ Y ω := le_max_right _ _
    have h2 : (t * v0 P - flat frames flags t a ω) / M ≤ Y ω / M :=
      div_le_div_of_nonneg_right (le_max_left _ _) hM.le
    have h3 := max_sub_le_pow (div_nonneg hY0 hM.le) hc1
    rw [div_pow, abs_of_nonneg hY0] at *
    exact (max_le_max (by linarith) le_rfl).trans h3
  have hint : Integrable (fun ω => |Y ω| ^ pe / M ^ pe / c ^ 79) P :=
    (hYp.div_const _).div_const _
  have hI : Integrable (fun ω => max ((t * v0 P - flat frames flags t a ω) / M - c) 0) P :=
    hint.mono' (((((flat_aemeas E.clocks t a).const_sub _).div_const _).sub_const _).max
      aemeasurable_const).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact hbd ω)
  refine ⟨hI, ?_⟩
  calc ∫ ω, max ((t * v0 P - flat frames flags t a ω) / M - c) 0 ∂P
      ≤ ∫ ω, |Y ω| ^ pe / M ^ pe / c ^ 79 ∂P := integral_mono hI hint hbd
    _ = (∫ ω, |Y ω| ^ pe ∂P) / M ^ pe / c ^ 79 := by rw [integral_div, integral_div]
    _ ≤ M ^ pe / M ^ pe / c ^ 79 := by gcongr
    _ = 1 / c ^ 79 := by rw [div_self (by positivity)]
    _ ≤ 1 / c := one_div_le_one_div_of_le hc0 (le_self_pow₀ hc1 (by norm_num))

/-! ### The upper tails over three neighbouring boxes of sticky width -/

/-- The largest reward weight over the boxes j − 1, j, j + 1. -/
def side3 (r t : Time) (v M : ℝ) (j : ℤ) (G : Film) : ℝ :=
  max (max (Gb r t v M (j - 1) G) (Gb r t v M j G)) (Gb r t v M (j + 1) G)

lemma side3_meas (r t : Time) (v M : ℝ) (j : ℤ) : Measurable (side3 r t v M j) :=
  ((Gb_meas r t v M _).max (Gb_meas r t v M _)).max (Gb_meas r t v M _)

lemma le_side3 (r t : Time) (v M : ℝ) {j d : ℤ} (hd : |d| ≤ 1) (G : Film) :
    Gb r t v M (j + d) G ≤ side3 r t v M j G := by
  obtain ⟨h1, h2⟩ := abs_le.mp hd
  obtain rfl | rfl | rfl : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  · rw [← sub_eq_add_neg]; exact le_max_of_le_left (le_max_left _ _)
  · rw [add_zero]; exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_right _ _

/-- An interval shorter than a box lies in the three boxes around any of its sites. -/
lemma Jmax_le_side {r t : Time} {v0 M : ℝ} (hM : 0 < M) {n : ℕ}
    (hnw : n < bw r) {a y : ℤ} (hy : y ∈ Finset.Icc a (a + n)) (G : Film) :
    Jmax t (t * v0) n a G / M ≤ side3 r t v0 M (y / (bw r : ℤ)) G := by
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup' (icc_ne a n)
    (fun y => pathTop t G y - t * v0)
  have hJ : Jmax t (t * v0) n a G = pathTop t G z - t * v0 := he
  have hw : 0 < bw r := bw_pos r
  have hd := div_sub_div_le hw z y
  have hzy : |z - y| ≤ n := by
    simp only [Finset.mem_Icc] at hy hz; rw [abs_le]; constructor <;> omega
  have hnw' : (n : ℤ) < bw r := by exact_mod_cast hnw
  have hd1 : |z / (bw r : ℤ) - y / (bw r : ℤ)| ≤ 1 := by
    by_contra hc
    rw [not_le] at hc
    have := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ |z / (bw r : ℤ) - y / (bw r : ℤ)| by omega)
      (show (0:ℤ) ≤ bw r by omega)
    linarith
  have hb := le_boxSup r (pathTop t) G z
  have hHb : Jmax t (t * v0) n a G / M ≤ Gb r t v0 M (z / (bw r : ℤ)) G := by
    rw [hJ]; unfold Gb
    exact div_le_div_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) hM.le
  have e : z / (bw r : ℤ) = y / (bw r : ℤ) + (z / (bw r : ℤ) - y / (bw r : ℤ)) := by ring
  rw [e] at hHb
  exact hHb.trans (le_side3 r t v0 M hd1 G)

/-- The rows of the discarded upper tails. -/
def Wside (r t : Time) (v M Bc : ℝ) (_i : ℕ) (j : ℤ) (G : Film) : ℝ :=
  max (side3 r t v M j G - Bc) 0

/-- The tails of the rows over three boxes: (2/c)/x at exponent 40. -/
lemma Wside_tail {ε K T : ℝ} (E : Triple α P ε K T) {t : Time} (h1 : 1 ≤ (α : ℝ) * t)
    (hT : (α : ℝ) * t ≤ T) {c : ℝ} (hc0 : 0 < c) (k i : ℕ) (j : ℤ) {x : ℝ} (hx : 0 < x) :
    P {ω | x < rowOf id t k (Wside (age α t) t (v0 P) (Mu α K t) c) i j ω} ≤
      ENNReal.ofReal ((2 / c / x) ^ (2 * 20)) := by
  set M := Mu α K t
  set Z := rows t (Gb (age α t) t (v0 P) M) k i
  have hsub : {ω | x < rowOf id t k (Wside (age α t) t (v0 P) M c) i j ω} ⊆
      ({ω | x + c < Z (j - 1) ω} ∪ {ω | x + c < Z j ω}) ∪ {ω | x + c < Z (j + 1) ω} := by
    intro ω hω
    have hω' : x < max (side3 (age α t) t (v0 P) M j (excerpt (cut t (rev k i)) t ω) - c) 0 := hω
    have h3 : x + c < side3 (age α t) t (v0 P) M j (excerpt (cut t (rev k i)) t ω) := by
      rcases le_total (side3 (age α t) t (v0 P) M j (excerpt (cut t (rev k i)) t ω) - c) 0 with h0
          | h0
      · rw [max_eq_right h0] at hω'; linarith
      · rw [max_eq_left h0] at hω'; linarith
    unfold side3 at h3
    rcases lt_max_iff.mp h3 with h | h
    · rcases lt_max_iff.mp h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have ht := fun j' => Gb_tail E h1 hT k i j' (x := x + c) (by linarith)
  set e : ℝ := (1 / (x + c)) ^ (2 * 40)
  have he0 : 0 ≤ e := by positivity
  have e3 : ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e = ENNReal.ofReal (3 * e) := by
    rw [← ENNReal.ofReal_add he0 he0, ← ENNReal.ofReal_add (by positivity) he0]
    congr 1; ring
  have hreal : 3 * e ≤ (2 / c / x) ^ (2 * 20) := by
    have hxc : 0 < x + c := by linarith
    have hsq : x * c ≤ (x + c) ^ 2 := by nlinarith [sq_nonneg (x - c), mul_pos hx hc0]
    have hpow : (x * c) ^ 40 ≤ (x + c) ^ (2 * 40) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hsq 40
    calc 3 * e = 3 / (x + c) ^ (2 * 40) := by simp only [e]; rw [one_div_pow]; ring
      _ ≤ 3 / (x * c) ^ 40 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      _ ≤ 2 ^ 40 / (x * c) ^ 40 := by gcongr; norm_num
      _ = (2 / c / x) ^ (2 * 20) := by
          rw [show 2 * 20 = 40 by norm_num, div_div, div_pow, mul_comm c x]
  calc P {ω | x < rowOf id t k (Wside (age α t) t (v0 P) M c) i j ω}
      ≤ P {ω | x + c < Z (j - 1) ω} + P {ω | x + c < Z j ω} + P {ω | x + c < Z (j + 1) ω} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e :=
        add_le_add (add_le_add (ht _) (ht _)) (ht _)
    _ = ENNReal.ofReal (3 * e) := e3
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- First box line, pathwise, with the upper tails over boxes of sticky width r. -/
lemma mean_path {f : Film} (hf : readyFilm f) {r t : Time} (h1 : 1 ≤ (r:ℝ)) {k : ℕ}
    {v0 M a L ε C₀ ρ ξ Bc μ γ : ℝ} (hra : (r:ℝ) = a * t) (hM : 0 < M) (ha : 0 < a)
    (hρ0 : 0 < ρ) (hρ : ρ * t ≤ r / 16)
    (hB : 0 ≤ Bc) (hn : 2 * (ρ * t / 8) + 1 ≤ ⌊ρ * t⌋₊)
    (hγ : 3 * (a * t) * ((C₀ + 3) * k / L) ≤ ρ * t / 8 * (γ * k))
    (hnum : -(μ * k) / 2 + ξ * k / 8 < -(2 * ε * k))
    (hboth : BothEvent (frames f) (marks (flags f)) t v0 M a L ε C₀ k)
    (htail : maxSum (rowOf id t k (Wside r t v0 M Bc)) k (21 * k) f ≤ ξ * k / 8)
    (hH : ∀ s ∈ signedBall k ⌊γ * k⌋₊, ∑ i ∈ range k,
      rowOf id t k (Wmean t v0 M Bc a (ρ * t / 8) ⌊ρ * t⌋₊) i (listOf s i) f < -(μ * k) / 2) :
    False := by
  obtain ⟨p, q, hpk, hwin, hvar, -, -, hsum, -, hzabs⟩ := hboth
  have ht0 : 0 < (t:ℝ) := pos_of_mul_pos_right (by linarith : 0 < a * (t:ℝ)) ha.le
  have hh0 : 0 < ρ * t / 8 := by positivity
  have hR : 3 * (a * t) * ∑ j ∈ range k, |zs a t p j| ≤ ρ * t / 8 * (γ * k) :=
    le_trans (mul_le_mul_of_nonneg_left hzabs (by positivity)) hγ
  obtain ⟨s, hs, hmem⟩ := centre_list ha ht0 hh0 hpk hR hn
  obtain ⟨sv, hsv, hlist⟩ := box_list h1 hpk (by rw [hra]; exact hvar)
  have hW := hH s hs
  have hT : ∑ i ∈ range k, rowOf id t k (Wside r t v0 M Bc) i (listOf sv i) f ≤ ξ * k / 8 :=
    (Finset.le_sup' (fun s => ∑ i ∈ range k, rowOf id t k (Wside r t v0 M Bc) i (listOf s i) f)
      hsv).trans htail
  have hnw : ⌊ρ * t⌋₊ < bw r := by
    have h2 := le_two_bw h1
    have h3 : (⌊ρ * t⌋₊ : ℝ) ≤ ρ * t := Nat.floor_le (by positivity)
    have : (⌊ρ * t⌋₊ : ℝ) < bw r := by linarith
    exact_mod_cast this
  have hpt : ∀ i ∈ range k, bs t v0 M q (k - 1 - i) ≤
      rowOf id t k (Wmean t v0 M Bc a (ρ * t / 8) ⌊ρ * t⌋₊) i (listOf s i) f +
        rowOf id t k (Wside r t v0 M Bc) i (listOf sv i) f := by
    intro i hi
    have hi' := mem_range.mp hi
    have hrev : rev k i = k - 1 - i := by simp only [rev, ite_eq_left hi']
    have hj1 : k - 1 - i + 1 = k - i := by omega
    have hwj : passage (frames f) f.val.2 (cut t (k - 1 - i)) (cut t (k - 1 - i) + t)
        (p (k - 1 - i)) (p (k - 1 - i + 1)) = ↑(q (k - 1 - i)) := by
      rw [flags_marks f, ← cut_succ']; exact hwin _ (by omega)
    have hq := reward_le_pathTop hf hwj
    have hy : p (k - 1 - i + 1) ∈ Finset.Icc (st a t (ρ * t / 8) i (listOf s i))
        (st a t (ρ * t / 8) i (listOf s i) + ⌊ρ * t⌋₊) := by
      rw [hj1]; exact hmem i hi'
    have hbX : bs t v0 M q (k - 1 - i) ≤ Jmax t (t * v0) ⌊ρ * t⌋₊ (st a t (ρ * t / 8) i
        (listOf s i)) (excerpt (cut t (k - 1 - i)) t f) / M := by
      unfold bs
      exact div_le_div_of_nonneg_right
        (by linarith [le_Jmax t (t * v0) ⌊ρ * t⌋₊ hy (excerpt (cut t (k - 1 - i)) t f)]) hM.le
    have hX1 := le_clipB_add hB (Jmax t (t * v0) ⌊ρ * t⌋₊ (st a t (ρ * t / 8) i (listOf s i))
      (excerpt (cut t (k - 1 - i)) t f) / M)
    have hX2 := Jmax_le_side (t := t) (v0 := v0) hM hnw hy (excerpt (cut t (k - 1 - i)) t f)
    rw [hj1] at hX2
    have hX3 : max (Jmax t (t * v0) ⌊ρ * t⌋₊ (st a t (ρ * t / 8) i (listOf s i))
        (excerpt (cut t (k - 1 - i)) t f) / M - Bc) 0 ≤
        max (side3 r t v0 M (p (k - i) / (bw r : ℤ)) (excerpt (cut t (k - 1 - i)) t f) - Bc) 0 :=
      max_le_max (by linarith) le_rfl
    show bs t v0 M q (k - 1 - i) ≤ clipB Bc (Jmax t (t * v0) ⌊ρ * t⌋₊
        (st a t (ρ * t / 8) i (listOf s i)) (excerpt (cut t (rev k i)) t f) / M) +
      max (side3 r t v0 M (listOf sv i) (excerpt (cut t (rev k i)) t f) - Bc) 0
    rw [hrev, hlist i hi'.le]
    linarith
  have hsum' : ∑ j ∈ range k, bs t v0 M q j = ∑ i ∈ range k, bs t v0 M q (k - 1 - i) :=
    (Finset.sum_range_reflect (bs t v0 M q) k).symm
  have hle := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hle
  linarith

/-- E:power-edge-box, first line. The first age depends on ρ and ξ alone. The interval has
⌊ρ α t⌋ + 1 sites. -/
theorem box_mean {ρ ξ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 16) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P]
      (ε K T : ℝ), Triple α P ε K T → ∀ t : Time, r₀ ≤ (α : ℝ) * t → (α : ℝ) * t ≤ T → ∀ a : ℤ,
      Integrable (fun ω => (Finset.Icc a (a + ⌊ρ * α * t⌋₊)).sup' (icc_ne a _)
        (fun y => flat frames flags t y ω - t * v0 P)) P ∧
      -(ξ * Mu α K t) ≤
        ∫ ω, (Finset.Icc a (a + ⌊ρ * α * t⌋₊)).sup' (icc_ne a _)
          (fun y => flat frames flags t y ω - t * v0 P) ∂P := by
  set lc := 1 + 12 * listConst 21 with hlcdef
  have hlc : 1 ≤ lc := by have := listConst_nonneg 21; linarith
  set Bc : ℝ := max (4 / ξ) (256 * lc / ξ) with hBcdef
  have hB4 : 4 / ξ ≤ Bc := le_max_left _ _
  have hBl : 256 * lc / ξ ≤ Bc := le_max_right _ _
  have hB1 : 1 ≤ Bc := le_trans (by rw [le_div_iff₀ hξ0]; linarith) hB4
  have hB0 : 0 < Bc := by linarith
  set μ := 3 * ξ / 4 with hμdef
  have hμ0 : 0 < μ := by positivity
  set κ := μ ^ 2 / (8 * Bc ^ 2) with hκdef
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : μ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hlog : 0 < Real.log (16 / κ) := Real.log_pos (by rw [lt_div_iff₀ hκ]; linarith)
  set γ := κ / (4 * Real.log (16 / κ)) with hγdef
  have hγ0 : 0 < γ := by positivity
  have hγκ : γ * Real.log (16 / κ) ≤ κ / 4 := le_of_eq (by simp only [γ]; field_simp)
  set C₀ := edgeC0
  have hC0 : 0 < C₀ := edgeC0_pos
  set L := max 1 (24 * (C₀ + 3) / (ρ * γ)) with hLdef
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : 24 * (C₀ + 3) ≤ ρ * γ * L := by
    have := le_max_right 1 (24 * (C₀ + 3) / (ρ * γ))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  set δ := ξ / 10 with hδdef
  obtain ⟨r₁, hr₁, ht₁⟩ := near_both hL1 (show 0 < δ by positivity) (show δ ≤ 1 by linarith)
  refine ⟨max r₁ (4 / ρ), hr₁.trans (le_max_left _ _), fun α P _ ε K T E t ht hT a => ?_⟩
  have h1 : 1 ≤ (α:ℝ) * t := hr₁.trans ((le_max_left _ _).trans ht)
  have htρ : 4 / ρ ≤ (α:ℝ) * t := (le_max_right _ _).trans ht
  have hα := E.pos
  have ht0 : (0:ℝ) < t := by linarith [Triple.time_ge h1]
  have hρt : 4 ≤ ρ * α * t := by rw [div_le_iff₀ hρ0] at htρ; linarith
  set n := ⌊ρ * α * t⌋₊ with hndef
  set M := Mu α K t with hMdef
  have hM : 0 < M := E.scale_pos (by linarith)
  have hFi := imax_int E.clocks E.pos t a n
  refine ⟨hFi, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set F : Film → ℝ := fun ω => (Finset.Icc a (a + n)).sup' (icc_ne a n)
    (fun y => flat frames flags t y ω - t * v0 P) with hFdef
  have hn : 2 * (ρ * α * t / 8) + 1 ≤ (n : ℝ) := floor_room hρt
  set h := ρ * α * t / 8 with hhdef
  have hready := film_ready E.clocks
  -- the clipped mean
  have hclip : ∫ ω, clipB Bc (F ω / M) ∂P ≤ -μ := by
    have hX : Integrable (fun ω => F ω / M) P := hFi.div_const M
    have hneg := neg_part E h1 hT a hB1
    have hP : Integrable (fun ω => max (-(F ω / M) - Bc) 0) P :=
      (hX.neg.sub (integrable_const Bc)).pos_part
    have hCi : Integrable (fun ω => clipB Bc (F ω / M)) P :=
      (integrable_const Bc).mono'
        ((clipB_meas Bc).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_clipB hB0.le _)
    have h2 : ∫ ω, max (-(F ω / M) - Bc) 0 ∂P ≤
        ∫ ω, max ((t * v0 P - flat frames flags t a ω) / M - Bc) 0 ∂P := by
      refine integral_mono hP hneg.1 fun ω => max_le_max ?_ le_rfl
      have hle : flat frames flags t a ω - t * v0 P ≤ F ω :=
        Finset.le_sup' (fun y => flat frames flags t y ω - t * v0 P)
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have e : -(F ω / M) = (-F ω) / M := by ring
      have : -(F ω / M) ≤ (t * v0 P - flat frames flags t a ω) / M := by
        rw [e]; exact div_le_div_of_nonneg_right (by linarith) hM.le
      linarith
    have h3 : ∫ ω, F ω / M ∂P < -ξ := by
      rw [integral_div, div_lt_iff₀ hM]; linarith
    have h4 : 1 / Bc ≤ ξ / 4 := by
      rw [div_le_iff₀ hB0]; rw [div_le_iff₀ hξ0] at hB4; linarith
    calc ∫ ω, clipB Bc (F ω / M) ∂P ≤ ∫ ω, (F ω / M + max (-(F ω / M) - Bc) 0) ∂P :=
          integral_mono hCi (hX.add hP) fun ω => clipB_le Bc _
      _ = ∫ ω, F ω / M ∂P + ∫ ω, max (-(F ω / M) - Bc) 0 ∂P := integral_add hX hP
      _ ≤ -μ := by simp only [μ]; linarith [hneg.2]
  -- the rows of centre lists
  set Wf := Wmean t (v0 P) M Bc α h n with hWfdef
  have hWm : ∀ i c, Measurable (Wf i c) := fun i c =>
    (clipB_meas Bc).comp ((Jmax_meas t _ n _).div_const M)
  have hmean : ∀ (k i : ℕ) (c : ℤ), ∫ ω, rowOf id t k Wf i c ω ∂P ≤ -μ := by
    intro k i c
    have e := integral_fam E.clocks (MeasurePreserving.id P) (Fm := Jmax t (t * v0 P) n)
        (fun b => Jmax_meas t _ n b)
      (fun f hf k b => Jmax_roll hf t _ n k b) (Φ := fun x => clipB Bc (x / M))
      ((clipB_meas Bc).comp (measurable_id.div_const M)) a (st α t h i c) (rev k i)
    have hae : (fun ω => clipB Bc (Jmax t (t * v0 P) n a (early t ω) / M)) =ᵐ[P]
        fun ω => clipB Bc (F ω / M) := by
      filter_upwards [hready] with ω hr
      rw [Jmax_early hr (tape_eq ω)]
    calc ∫ ω, rowOf id t k Wf i c ω ∂P
        = ∫ ω, clipB Bc (Jmax t (t * v0 P) n (st α t h i c)
            (excerpt (cut t (rev k i)) t ω) / M) ∂P := rfl
      _ = _ := e
      _ = ∫ ω, clipB Bc (F ω / M) ∂P := integral_congr_ae hae
      _ ≤ -μ := hclip
  have hHk : ∀ k : ℕ, P.real {ω | ∃ s ∈ signedBall k ⌊γ * k⌋₊,
      -(μ * k) / 2 ≤ ∑ i ∈ range k, rowOf id t k Wf i (listOf s i) ω} ≤
        Real.exp (-(κ * k) / 2) := by
    intro k
    refine (lists_hoeffding (rowOf_indep E.clocks (MeasurePreserving.id P) t k hWm)
        (rowOf_meas measurable_id t k hWm) hB0
      hμ0.le (fun i j ω => abs_clipB hB0.le _) (hmean k) (signedBall k ⌊γ * k⌋₊)
      (fun s => listOf s) k).trans ?_
    have e : -(k * μ ^ 2) / (8 * Bc ^ 2) = -(κ * k) := by simp only [κ]; ring
    rw [e]
    exact lists_small hκ (by linarith) hγ0.le hγκ k
  -- the rows of the upper tails
  set Wt := Wside (age α t) t (v0 P) M Bc with hWtdef
  have hWt : ∀ i j, Measurable (Wt i j) := fun i j =>
    ((side3_meas _ t (v0 P) M j).sub_const _).max measurable_const
  have hTk : ∀ k : ℕ, 1 ≤ k →
      P.real {ω | ξ * k / 8 < maxSum (rowOf id t k Wt) k (21 * k) ω} ≤ 1 / 16 := by
    intro k hk
    have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
    refine (maxSum_markov (rowOf_indep E.clocks (MeasurePreserving.id P) t k hWt)
        (rowOf_meas measurable_id t k hWt)
      (fun i j ω => show 0 ≤ max _ 0 from le_max_right _ _) (q := 20) (by norm_num)
      (b := 2 / Bc) (by positivity)
      (fun x hx i j => Wside_tail E h1 hT hB0 k i j hx) (c := 21) le_rfl
      (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h5 : 2 * lc / Bc ≤ ξ / 128 := by
      rw [div_le_iff₀ hB0]; rw [div_le_iff₀ hξ0] at hBl; nlinarith
    have e : (1 + 12 * listConst 21) * (2 / Bc) * k = (2 * lc / Bc) * k := by
      simp only [lc]; ring
    rw [e]; nlinarith
  -- one large k
  obtain ⟨k, hkb, hk1, hke⟩ := ((ht₁ α P ε K T E t ((le_max_left _ _).trans ht) hT).and
      ((eventually_ge_atTop 1).and
    (exp_half_eventually hκ (show (0:ℝ) < 1 / 16 by norm_num)))).exists
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hγ' := centre_rate (a := α) (ρ := ρ * α) (C₀ := C₀) (k := k) (L := L) (by positivity) hγ0
    (by linarith) (by linarith [mul_le_mul_of_nonneg_left hL hα.le]) ht0
  have hnum : -(μ * k) / 2 + ξ * k / 8 < -(2 * δ * k) := by
    simp only [μ, δ]; nlinarith [mul_pos hξ0 (show (0:ℝ) < k by linarith)]
  set S := {ω | BothEvent (frames ω) (marks (flags ω)) t (v0 P) M α L δ C₀ k} with hSdef
  set E1 := {ω | ξ * k / 8 < maxSum (rowOf id t k Wt) k (21 * k) ω} with hE1def
  set E2 := {ω | ∃ s ∈ signedBall k ⌊γ * k⌋₊,
    -(μ * k) / 2 ≤ ∑ i ∈ range k, rowOf id t k Wf i (listOf s i) ω} with hE2def
  set E3 := {ω | ¬ (tape ω = (frames ω, marks (flags ω)) ∧ good (frames ω) ∧ exactDepth (frames ω))}
    with hE3def
  have hsub : S ⊆ E1 ∪ E2 ∪ E3 := by
    intro ω hω
    by_contra hn'
    simp only [Set.mem_union, not_or] at hn'
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn'
    have hn1 : ¬ (ξ * k / 8 < maxSum (rowOf id t k Wt) k (21 * k) ω) := hn1
    have hn2 : ¬ (∃ s ∈ signedBall k ⌊γ * k⌋₊,
        -(μ * k) / 2 ≤ ∑ i ∈ range k, rowOf id t k Wf i (listOf s i) ω) := hn2
    have hn3 : ¬ ¬ (tape ω = (frames ω, marks (flags ω)) ∧ good (frames ω) ∧ exactDepth
        (frames ω)) := hn3
    obtain ⟨htp, hgd, hed⟩ := not_not.mp hn3
    have hf : readyFilm ω := ⟨hgd, hed⟩
    have hω' : BothEvent (frames ω) (marks (flags ω)) t (v0 P) M α L δ C₀ k := hω
    have hH : ∀ s ∈ signedBall k ⌊γ * k⌋₊,
        ∑ i ∈ range k, rowOf id t k Wf i (listOf s i) ω < -(μ * k) / 2 := fun s hs =>
      not_le.mp fun h' => hn2 ⟨s, hs, h'⟩
    have hαt : (0:ℝ) ≤ α * t := by linarith
    have hb : ρ * α * t ≤ ((age α t : Time) : ℝ) / 16 := by
      rw [age_coe]; linarith [mul_le_mul_of_nonneg_right hρ.le hαt]
    exact mean_path hf (by rw [age_coe]; exact h1) (age_coe α t) hM hα (by positivity) hb
      hB0.le hn hγ' hnum hω' (not_lt.mp hn1) hH
  have hc' := measureReal_mono (μ := P) hsub (measure_ne_top _ _)
  have u1 := measureReal_union_le (μ := P) (E1 ∪ E2) E3
  have u2 := measureReal_union_le (μ := P) E1 E2
  have hE3 : P.real E3 = 0 := null_tape (g := id) E.clocks (ae_of_all _ tape_eq)
  have hE1 := hTk k hk1
  have hE2 := hHk k
  linarith

/-- E:power-edge-box, second line. The constant and the first age depend on ρ alone. -/
theorem box_reach {ρ : ℝ} (hρ0 : 0 < ρ) :
    ∃ Cρ r₀ : ℝ, 0 < Cρ ∧ 1 ≤ r₀ ∧ ∀ (α : unitInterval) (P : Measure Film)
      [IsProbabilityMeasure P] (ε K T : ℝ), Triple α P ε K T → ∀ t : Time,
      r₀ ≤ (α : ℝ) * t → (α : ℝ) * t ≤ T → ∀ a : ℤ,
      (0.99 : ℝ) ≤ P.real {ω | ∃ y ∈ Finset.Icc a (a + ⌊ρ * α * t⌋₊), ∃ x q : ℤ,
        (y : ℝ) + 0.9 * α * t ≤ x ∧
        passage (frames ω) (marks (flags ω)) 0 t x y = ↑q ∧
        (t:ℝ) * v0 P - Cρ * Mu α K t ≤ q} := by
  set μ : ℝ := 1 / 400 with hμdef
  have hμ0 : 0 < μ := by norm_num [μ]
  set κ : ℝ := μ ^ 2 / (8 * 1 ^ 2) with hκdef
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by norm_num [κ, μ]
  have hlog : 0 < Real.log (16 / κ) := Real.log_pos (by rw [lt_div_iff₀ hκ]; linarith)
  set γ := κ / (4 * Real.log (16 / κ)) with hγdef
  have hγ0 : 0 < γ := by positivity
  have hγκ : γ * Real.log (16 / κ) ≤ κ / 4 := le_of_eq (by simp only [γ]; field_simp)
  set C₀ := edgeC0
  have hC0 : 0 < C₀ := edgeC0_pos
  set Cr : ℝ := 400 * (C₀ + 2) with hCrdef
  have hCr : 0 < Cr := by positivity
  set L := max (4000 * (C₀ + 3)) (24 * (C₀ + 3) / (ρ * γ)) with hLdef
  have hL4 : 4000 * (C₀ + 3) ≤ L := le_max_left _ _
  have hL1 : 1 ≤ L := le_trans (by linarith) hL4
  have hL0 : 0 < L := by linarith
  have hL : 24 * (C₀ + 3) ≤ ρ * γ * L := by
    have := le_max_right (4000 * (C₀ + 3)) (24 * (C₀ + 3) / (ρ * γ))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hfail : (C₀ + 2) / Cr + 10 * (C₀ + 3) / L ≤ 1 / 200 := by
    have e1 : (C₀ + 2) / Cr = 1 / 400 := by
      simp only [Cr]; field_simp
    have e2 : 10 * (C₀ + 3) / L ≤ 1 / 400 := by rw [div_le_iff₀ hL0]; linarith
    rw [e1]; linarith
  obtain ⟨r₁, hr₁, ht₁⟩ := near_both hL1 one_pos le_rfl
  refine ⟨Cr, max r₁ (4 / ρ), hCr, hr₁.trans (le_max_left _ _),
    fun α P _ ε K T E t ht hT a => ?_⟩
  have h1 : 1 ≤ (α:ℝ) * t := hr₁.trans ((le_max_left _ _).trans ht)
  have htρ : 4 / ρ ≤ (α:ℝ) * t := (le_max_right _ _).trans ht
  have hα := E.pos
  have ht0 : (0:ℝ) < t := by linarith [Triple.time_ge h1]
  have hρt : 4 ≤ ρ * α * t := by rw [div_le_iff₀ hρ0] at htρ; linarith
  set n := ⌊ρ * α * t⌋₊ with hndef
  set M := Mu α K t with hMdef
  have hM : 0 < M := E.scale_pos (by linarith)
  have hn : 2 * (ρ * α * t / 8) + 1 ≤ (n : ℝ) := floor_room hρt
  by_contra hlt
  rw [not_le, show (0.99 : ℝ) = 99 / 100 by norm_num] at hlt
  set D : ℝ := 0.9 * α * t with hDdef
  have hD : D ≤ 9 / 10 * (α * t) :=
    le_of_eq (show (0.9 : ℝ) * α * t = 9 / 10 * (α * t) by norm_num; ring)
  set Cq : ℝ := t * v0 P - Cr * M with hCqdef
  set h := ρ * α * t / 8 with hhdef
  have hready := film_ready E.clocks
  -- the success probability at the interval itself
  have hS : P.real {ω | early t ω ∈ Sset t D Cq n a} < 99 / 100 := by
    have hae : {ω | early t ω ∈ Sset t D Cq n a} =ᵐ[P]
        {ω | ∃ y ∈ Finset.Icc a (a + n), ∃ x q : ℤ, (y : ℝ) + D ≤ x ∧
          passage (frames ω) (marks (flags ω)) 0 t x y = ↑q ∧ Cq ≤ q} := by
      filter_upwards [hready] with ω hr
      have hv2 := flags_marks ω
      constructor
      · rintro ⟨y, hy, x, q, hxy, hp, hq⟩
        rw [probe_early_iff hr, hv2] at hp
        obtain ⟨q', hq'⟩ := WithBot.ne_bot_iff_exists.mp
          (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hp))
        refine ⟨y, hy, x, q', hxy, hq'.symm, ?_⟩
        rw [← hq', WithBot.coe_le_coe] at hp
        have : (q : ℝ) ≤ q' := by exact_mod_cast hp
        linarith
      · rintro ⟨y, hy, x, q, hxy, hp, hq⟩
        exact ⟨y, hy, x, q, hxy,
          (probe_early_iff hr t x y q).mpr (le_of_eq (by rw [hv2, hp])), hq⟩
    rw [measureReal_congr hae]
    exact hlt
  -- the rows of centre lists
  set Wf := Wreach t D Cq α h n with hWfdef
  have hWm : ∀ i c, Measurable (Wf i c) := fun i c => (Sind_meas t D Cq n _).sub_const _
  have hmean : ∀ (k i : ℕ) (c : ℤ), ∫ ω, rowOf id t k Wf i c ω ∂P ≤ -μ := by
    intro k i c
    have e := integral_fam E.clocks (MeasurePreserving.id P) (Fm := Sind t D Cq n)
        (fun b => Sind_meas t D Cq n b)
      (fun f hf k b => Sind_roll hf t D Cq n k b) (Φ := fun x => x - 397 / 400)
      (measurable_id.sub_const _) a (st α t h i c) (rev k i)
    have hI : Integrable (fun ω => Sind t D Cq n a (early t ω)) P :=
      (integrable_const 1).mono' ((Sind_meas t D Cq n a).comp
        ((early_meas t).comp measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Sind_nonneg _ _ _ _ _ _)]
          exact Sind_le_one _ _ _ _ _ _)
    have hind : ∫ ω, Sind t D Cq n a (early t ω) ∂P =
        P.real {ω | early t ω ∈ Sset t D Cq n a} := by
      classical
      have e2 : (fun ω => Sind t D Cq n a (early t ω)) =
          {ω | early t ω ∈ Sset t D Cq n a}.indicator 1 := by
        funext ω; simp only [Sind, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      rw [e2, integral_indicator_one (s := {ω | early t ω ∈ Sset t D Cq n a})
        ((early_meas t).comp measurable_id (Sset_meas t D Cq n a))]
    calc ∫ ω, rowOf id t k Wf i c ω ∂P
        = ∫ ω, (Sind t D Cq n (st α t h i c) (excerpt (cut t (rev k i)) t ω) - 397 / 400)
            ∂P := rfl
      _ = ∫ ω, (Sind t D Cq n a (early t ω) - 397 / 400) ∂P := e
      _ = P.real {ω | early t ω ∈ Sset t D Cq n a} - 397 / 400 := by
          rw [integral_sub hI (integrable_const _), hind, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ -μ := by simp only [μ]; linarith
  have hWb : ∀ (k i : ℕ) (j : ℤ) (ω : Film), |rowOf id t k Wf i j ω| ≤ 1 := by
    intro k i j ω
    have h0 := Sind_nonneg t D Cq n (st α t h i j) (excerpt (cut t (rev k i)) t ω)
    have h1' := Sind_le_one t D Cq n (st α t h i j) (excerpt (cut t (rev k i)) t ω)
    show |Sind t D Cq n (st α t h i j) (excerpt (cut t (rev k i)) t ω) - 397 / 400| ≤ 1
    rw [abs_le]; constructor <;> linarith
  have hHk : ∀ k : ℕ, P.real {ω | ∃ s ∈ signedBall k ⌊γ * k⌋₊,
      -(μ * k) / 2 ≤ ∑ i ∈ range k, rowOf id t k Wf i (listOf s i) ω} ≤
        Real.exp (-(κ * k) / 2) := by
    intro k
    refine (lists_hoeffding (rowOf_indep E.clocks (MeasurePreserving.id P) t k hWm)
        (rowOf_meas measurable_id t k hWm)
      one_pos hμ0.le (hWb k) (hmean k) (signedBall k ⌊γ * k⌋₊) (fun s => listOf s) k).trans ?_
    have e : -(k * μ ^ 2) / (8 * 1 ^ 2) = -(κ * k) := by simp only [κ]; ring
    rw [e]
    exact lists_small hκ (by linarith) hγ0.le hγκ k
  -- one large k
  obtain ⟨k, hkb, hk1, hke⟩ := ((ht₁ α P ε K T E t ((le_max_left _ _).trans ht) hT).and
      ((eventually_ge_atTop 1).and
    (exp_half_eventually hκ (show (0:ℝ) < 1 / 16 by norm_num)))).exists
  have hγ' := centre_rate (a := α) (ρ := ρ * α) (C₀ := C₀) (k := k) (L := L) (by positivity) hγ0
    (by linarith) (by linarith [mul_le_mul_of_nonneg_left hL hα.le]) ht0
  set S := {ω | BothEvent (frames ω) (marks (flags ω)) t (v0 P) M α L 1 C₀ k} with hSdef
  set E2 := {ω | ∃ s ∈ signedBall k ⌊γ * k⌋₊,
    -(μ * k) / 2 ≤ ∑ i ∈ range k, rowOf id t k Wf i (listOf s i) ω} with hE2def
  set E3 := {ω | ¬ (tape ω = (frames ω, marks (flags ω)) ∧ good (frames ω) ∧ exactDepth (frames ω))}
    with hE3def
  have hsub : S ⊆ E2 ∪ E3 := by
    intro ω hω
    by_cases h3 : ω ∈ E3
    · exact Or.inr h3
    left
    have h3' : ¬ ¬ (tape ω = (frames ω, marks (flags ω)) ∧ good (frames ω) ∧ exactDepth
        (frames ω)) := h3
    obtain ⟨htp, hgd, hed⟩ := not_not.mp h3'
    have hf : readyFilm ω := ⟨hgd, hed⟩
    have hω' : BothEvent (frames ω) (marks (flags ω)) t (v0 P) M α L 1 C₀ k := hω
    obtain ⟨s, hs, hsum⟩ := reach_path hf (Triple.time_ge h1) hM hα (by positivity) hn hγ' hCr
      hfail hD (BothEvent.weaken α.2.2 hω')
    show ∃ s ∈ signedBall k ⌊γ * k⌋₊, _
    exact ⟨s, hs, hsum⟩
  have hc' := measureReal_mono (μ := P) hsub (measure_ne_top _ _)
  have u1 := measureReal_union_le (μ := P) E2 E3
  have hE3 : P.real E3 = 0 := null_tape (g := id) E.clocks (ae_of_all _ tape_eq)
  have hE2 := hHk k
  linarith

end TetrominoDeposition.Mix.Edge
