/-
Le Chen. The edge, module 2: the weights of a box of sticky width
α t, for the reward and for the reach to either side, their rows and their tails.
The reach to the left takes the place of the depth of the search.
-/
module

public import TetrominoDeposition.Mix.Edge.Sizes

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal Nat

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

/-! ### The reach to the left -/

section Left

open Classical

variable {f : Film}

/-- The largest leftward reach into y inside a window of duration s. -/
def leftTop (s : Time) (g : Film) (y : ℤ) : ℝ :=
  ⨆ m : ℕ, if ∃ q : ℤ, probe (initialWindow s) (y - m) y q (tape g) then (m : ℝ) else 0

lemma leftTop_meas (s : Time) (y : ℤ) : Measurable fun g => leftTop s g y := by
  unfold leftTop
  refine Measurable.iSup fun m => Measurable.ite ?_ measurable_const measurable_const
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun q => probe_film_meas _ _ _ _

lemma leftTop_nonneg (s : Time) (g : Film) (y : ℤ) : 0 ≤ leftTop s g y :=
  Real.iSup_nonneg fun m => by split_ifs <;> positivity

lemma leftTerm_le (hf : readyFilm f) (a s : Time) (y : ℤ) (m : ℕ) :
    (if ∃ q : ℤ, probe (initialWindow s) (y - m) y q (tape (excerpt a s f)) then (m : ℝ)
      else 0) ≤ outward false (frames f) (flags f) a (a + s) y := by
  split_ifs with h
  · obtain ⟨q, hq⟩ := h
    rw [probe_excerpt hf] at hq
    have hne : passage (frames f) (marks (flags f)) a (a + s) (y - m) y ≠ ⊥ := by
      rw [← flags_marks f]; exact ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq)
    have h2 := ((reach_interval hf.1 le_self_add).mp hne).1
    have hm : m ≤ outward false (frames f) (flags f) a (a + s) y := by omega
    exact_mod_cast hm
  · positivity

lemma left_le (hf : readyFilm f) {a s : Time} {x y : ℤ}
    (h : passage (frames f) f.val.2 a (a + s) x y ≠ ⊥) :
    ((y - x : ℤ) : ℝ) ≤ leftTop s (excerpt a s f) y := by
  rcases le_or_gt y x with hxy | hxy
  · have h0 : ((y - x : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : y - x ≤ 0)
    exact h0.trans (leftTop_nonneg _ _ _)
  · obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp h
    have hx : y - (((y - x).toNat : ℕ) : ℤ) = x := by omega
    have hp : ∃ q : ℤ,
        probe (initialWindow s) (y - (((y - x).toNat : ℕ) : ℤ)) y q (tape (excerpt a s f)) :=
      ⟨v, by rw [hx, probe_excerpt hf, ← hv]⟩
    unfold leftTop
    refine le_ciSup_of_le ⟨_, by rintro _ ⟨m, rfl⟩; exact leftTerm_le hf a s y m⟩
      (y - x).toNat ?_
    rw [ite_eq_left hp]
    exact_mod_cast Int.self_le_toNat (y - x)

lemma leftTop_le (hf : readyFilm f) (a s : Time) (y : ℤ) :
    leftTop s (excerpt a s f) y ≤ outward false (frames f) (flags f) a (a + s) y := by
  unfold leftTop
  exact ciSup_le (leftTerm_le hf a s y)

lemma leftTop_roll (hf : readyFilm f) (a s : Time) (k y : ℤ) :
    leftTop s (roll k (excerpt a s f)) (y + k) = leftTop s (excerpt a s f) y := by
  unfold leftTop
  have h : ∀ (m : ℕ) (q : ℤ), probe (initialWindow s) (y + k - m) (y + k) q
      (tape (roll k (excerpt a s f))) ↔ probe (initialWindow s) (y - m) y q
      (tape (excerpt a s f)) := fun m q => by
    rw [show y + k - (m:ℤ) = (y - m) + k by ring]; exact shift_probe hf a s k _ _ _
  congr 1
  funext m
  exact if_congr (exists_congr fun q => h m q) rfl rfl

lemma leftTop_roll_early (hf : readyFilm f) (t : Time) (k y : ℤ) :
    leftTop t (early t (roll k f)) (y + k) = leftTop t (early t f) y := by
  rw [← roll_early, ← excerpt_zero']; exact leftTop_roll hf 0 t k y

end Left

/-- The reach to either side. -/
def sideTop (right : Bool) (s : Time) (g : Film) (y : ℤ) : ℝ :=
  if right then reachTop s g y else leftTop s g y

lemma sideTop_meas (b : Bool) (s : Time) (y : ℤ) : Measurable fun g => sideTop b s g y := by
  cases b
  · exact leftTop_meas s y
  · exact reachTop_meas s y

lemma sideTop_nonneg (b : Bool) (s : Time) (g : Film) (y : ℤ) : 0 ≤ sideTop b s g y := by
  cases b
  · exact leftTop_nonneg s g y
  · exact reachTop_nonneg s g y

lemma sideTop_le {f : Film} (hf : readyFilm f) (b : Bool) (a s : Time) (y : ℤ) :
    sideTop b s (excerpt a s f) y ≤ outward b (frames f) (flags f) a (a + s) y := by
  cases b
  · exact leftTop_le hf a s y
  · exact reachTop_le hf a s y

lemma sideTop_roll_early {f : Film} (hf : readyFilm f) (b : Bool) (t : Time) (k y : ℤ) :
    sideTop b t (early t (roll k f)) (y + k) = sideTop b t (early t f) y := by
  cases b
  · exact leftTop_roll_early hf t k y
  · exact reachTop_roll_early hf t k y

/-! ### The weights of a box of width r and their rows -/

/-- The reward of the best path into box j above t v, in units of M. -/
def Gb (r t : Time) (v M : ℝ) (j : ℤ) (G : Film) : ℝ :=
  max (boxSup r (pathTop t) j G - t * v) 0 / M

/-- The largest reach into box j from one side beyond r, in units of r. -/
def Gz (right : Bool) (r t : Time) (j : ℤ) (G : Film) : ℝ :=
  max (boxSup r (sideTop right t) j G - r) 0 / r

lemma Gb_meas (r t : Time) (v M : ℝ) (j : ℤ) : Measurable (Gb r t v M j) :=
  (((boxSup_meas r (fun y => pathTop_meas t y) j).sub_const _).max measurable_const).div_const _

lemma Gz_meas (b : Bool) (r t : Time) (j : ℤ) : Measurable (Gz b r t j) :=
  (((boxSup_meas r (fun y => sideTop_meas b t y) j).sub_const _).max
    measurable_const).div_const _

lemma Gb_nonneg (r t : Time) (v : ℝ) {M : ℝ} (hM : 0 ≤ M) (j : ℤ) (G : Film) :
    0 ≤ Gb r t v M j G := div_nonneg (le_max_right _ _) hM

lemma Gz_nonneg (b : Bool) (r t : Time) (j : ℤ) (G : Film) : 0 ≤ Gz b r t j G :=
  div_nonneg (le_max_right _ _) r.2

/-- The rows of a weight, time reversed: row i is the window k − 1 − i. -/
def rows (t : Time) (H : ℤ → Film → ℝ) (k i : ℕ) (j : ℤ) (f : Film) : ℝ :=
  H j (excerpt (cut t (rev k i)) t f)

lemma rows_meas (t : Time) {H : ℤ → Film → ℝ} (hH : ∀ j, Measurable (H j)) (k i : ℕ) (j : ℤ) :
    Measurable (rows t H k i j) := (hH j).comp (excerpt_meas _ _)

section Law

variable {α : unitInterval} {P : Measure Film} [IsProbabilityMeasure P]

lemma rows_indep (hc : MarkedClocks α P frames flags) (t : Time) {H : ℤ → Film → ℝ}
    (hH : ∀ j, Measurable (H j)) (k : ℕ) : iIndepFun (row (rows t H k)) P := by
  have hm : Measurable fun (G : Film) (j : ℤ) => H j G := Measurable.of_eval fun j => hH j
  exact ((excerpts_indep hc t).precomp (rev_injective k)).comp
    (fun _ (G : Film) (j : ℤ) => H j G) (fun _ => hm)

/-- Every box of every row has the law of the box at zero, here for boxes of width r. -/
lemma rows_law (hc : MarkedClocks α P frames flags) (r t : Time) {F : Film → ℤ → ℝ}
    (hF : ∀ y, Measurable fun G => F G y)
    (hroll : ∀ f, readyFilm f → ∀ k y, F (early t (roll k f)) (y + k) = F (early t f) y)
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (k i : ℕ) (j : ℤ) (x : ℝ) :
    P {f | x < rows t (fun j G => Φ (boxSup r F j G)) k i j f} =
      P {f | x < Φ (boxSup r F 0 (early t f))} := by
  have hH : ∀ j, Measurable fun G => Φ (boxSup r F j G) := fun j =>
    hΦ.comp (boxSup_meas r hF j)
  have h1 := row_law hc (MeasurePreserving.id P) (hH j) t (rev k i) x
  refine Eq.trans h1 ?_
  set m := -(j * bw r)
  have hae : ∀ᵐ f ∂P, boxSup r F j (early t f) = boxSup r F 0 (early t (roll m f)) :=
    (film_ready hc).mono fun f hf => boxSup_shift r j (fun y => hroll f hf m y)
  have hS : MeasurableSet {f | x < Φ (boxSup r F 0 (early t f))} :=
    measurableSet_lt measurable_const ((hH 0).comp (early_meas t))
  calc P {f | x < Φ (boxSup r F j (early t f))}
      = P {f | x < Φ (boxSup r F 0 (early t (roll m f)))} :=
        measure_congr (hae.mono fun f hf => by simp only [Set.mem_ofPred_eq, hf])
    _ = P (roll m ⁻¹' {f | x < Φ (boxSup r F 0 (early t f))}) := rfl
    _ = _ := (roll_mp hc m).measure_preimage hS.nullMeasurableSet

lemma Gb_law (hc : MarkedClocks α P frames flags) (r t : Time) (v M : ℝ) (k i : ℕ) (j : ℤ)
    (x : ℝ) : P {f | x < rows t (Gb r t v M) k i j f} = P {f | x < Gb r t v M 0 (early t f)} :=
  rows_law hc r t (fun y => pathTop_meas t y) (fun _ hf k y => pathTop_roll_early hf t k y)
    (Φ := fun s => max (s - t * v) 0 / M) (by fun_prop) k i j x

lemma Gz_law (hc : MarkedClocks α P frames flags) (b : Bool) (r t : Time) (k i : ℕ) (j : ℤ)
    (x : ℝ) : P {f | x < rows t (Gz b r t) k i j f} = P {f | x < Gz b r t 0 (early t f)} :=
  rows_law hc r t (fun y => sideTop_meas b t y) (fun _ hf k y => sideTop_roll_early hf b t k y)
    (Φ := fun s => max (s - r) 0 / r) (by fun_prop) k i j x

/-- The tail of the reach weights, from the Poisson law with mean α t. -/
theorem Gz_tail (hc : MarkedClocks α P frames flags) (b : Bool) {t : Time}
    (h1 : 1 ≤ (α : ℝ) * t) (k i : ℕ) (j : ℤ) {x : ℝ} (hx : 0 < x) :
    P {f | x < rows t (Gz b (age α t) t) k i j f} ≤
      ENNReal.ofReal ((bz 1 (age α t) / x) ^ (2 * 40)) := by
  rw [Gz_law hc]
  obtain ⟨r, hrd⟩ : ∃ r, r = age α t := ⟨_, rfl⟩
  rw [← hrd]
  have hr1 : 1 ≤ (r : ℝ) := by rw [hrd, age_coe]; exact h1
  have hr0 : 0 < (r : ℝ) := by linarith
  set U : ℤ → Set Film := fun y =>
    {f | (r : ℝ) + x * r ≤ (outward b (frames f) (flags f) 0 t y : ℝ)}
  have hsub : {f | x < Gz b r t 0 (early t f)} ≤ᵐ[P] ⋃ y ∈ box (bw r) 0, U y := by
    filter_upwards [film_ready hc] with f hf hs
    have hs' : x < Gz b r t 0 (early t f) := hs
    show f ∈ ⋃ y ∈ box (bw r) 0, U y
    unfold Gz at hs'
    rw [lt_div_iff₀ hr0] at hs'
    have hpos : 0 < x * r := mul_pos hx hr0
    have hmax : x * r < boxSup r (sideTop b t) 0 (early t f) - r := by
      rcases le_total (boxSup r (sideTop b t) 0 (early t f) - r) 0 with h | h
      · rw [max_eq_right h] at hs'; linarith
      · rw [max_eq_left h] at hs'; exact hs'
    obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' (box_nonempty (bw_pos r) 0)
      (fun y => sideTop b t (early t f) y)
    have hreach := sideTop_le hf b 0 t y
    rw [excerpt_zero', zero_add] at hreach
    simp only [Set.mem_iUnion]
    refine ⟨y, hy, ?_⟩
    show (r : ℝ) + x * r ≤ (outward b (frames f) (flags f) 0 t y : ℝ)
    have hb : boxSup r (sideTop b t) 0 (early t f) = sideTop b t (early t f) y := he
    linarith
  have hrr : (fraction α * (t - 0) : ℝ≥0) = r := by rw [tsub_zero, hrd]; rfl
  have hU : ∀ y, P.real (U y) ≤ Real.exp 1 * Real.exp (-(x * r) / Real.sqrt r) := fun y => by
    have h := outward_law hc (zero_le (a := t)) y b
    rw [hrr] at h
    exact poisson_tail h hr1 _
  have hreal : P.real (⋃ y ∈ box (bw r) 0, U y) ≤ (bz 1 r / x) ^ (2 * 40) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun y _ => hU y).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((box (bw r) 0).card : ℝ) ≤ r := by
      simp only [box, zero_mul, zero_add, one_mul, Int.card_Ico, sub_zero, Int.toNat_natCast]
      exact bw_le hr1
    set s := Real.sqrt r
    have hs : 0 < s := Real.sqrt_pos.mpr hr0
    have hs2 : s ^ 2 = r := Real.sq_sqrt hr0.le
    have he : -(x * r) / s = -(x * s) := by
      rw [← hs2]; field_simp
    rw [he]
    have hexp := exp_neg_le (mul_pos hx hs)
    have hf : (0:ℝ) < (80 ! : ℝ) := by exact_mod_cast Nat.factorial_pos 80
    rw [div_pow, bz_pow one_pos hr0, one_mul]
    have hxs : (x * s) ^ 80 = x ^ (2 * 40) * (r:ℝ) ^ 40 := by
      rw [← hs2, mul_pow, ← pow_mul]
    calc ((box (bw r) 0).card : ℝ) * (Real.exp 1 * Real.exp (-(x * s)))
        ≤ r * (Real.exp 1 * ((80 ! : ℝ) / (x * s) ^ 80)) := by gcongr
      _ = Real.exp 1 * (80 ! : ℝ) * r / (r:ℝ) ^ 40 / x ^ (2 * 40) := by
        rw [hxs]; field_simp
  refine (measure_mono_ae hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The tail of the reward weights below the horizon. -/
theorem Gb_tail {ε K T : ℝ} (E : Triple α P ε K T) {t : Time} (h1 : 1 ≤ (α : ℝ) * t)
    (hT : (α : ℝ) * t ≤ T) (k i : ℕ) (j : ℤ) {x : ℝ} (hx : 0 < x) :
    P {f | x < rows t (Gb (age α t) t (v0 P) (Mu α K t)) k i j f} ≤
      ENNReal.ofReal ((1 / x) ^ (2 * 40)) := by
  set M := Mu α K t
  have hM : 0 < M := E.scale_pos (by linarith)
  rw [Gb_law E.clocks]
  have hle : ∀ᵐ f ∂P, M * Gb (age α t) t (v0 P) M 0 (early t f) ≤ Xs P α t f := by
    filter_upwards [film_ready E.clocks] with f hr
    have e : M * Gb (age α t) t (v0 P) M 0 (early t f) =
        max (boxSup (age α t) (pathTop t) 0 (early t f) - t * v0 P) 0 := by
      unfold Gb; field_simp
    rw [e]
    refine max_le ?_ (Xs_nonneg _ _ _ _)
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun y hy => ?_
    rw [pathTop_early hr, flags_marks f]
    have h3 := le_Xs (P := P) (box_zero_sub_sites hy) f
    have e2 : lineScore (frames f) (marks (flags f)) y (initialWindow t) .output 0 =
        flat frames flags t y f := rfl
    rw [e2]; linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun f => by positivity)
    (E.Xs_pow t) ((x * M) ^ pe)
  have hsub : {f | x < Gb (age α t) t (v0 P) M 0 (early t f)} ≤ᵐ[P]
      {f | (x * M) ^ pe ≤ |Xs P α t f| ^ pe} := by
    filter_upwards [hle] with f hf hs
    have hs' : x < Gb (age α t) t (v0 P) M 0 (early t f) := hs
    show (x * M) ^ pe ≤ |Xs P α t f| ^ pe
    have : x * M ≤ |Xs P α t f| := by
      calc x * M ≤ M * Gb (age α t) t (v0 P) M 0 (early t f) := by nlinarith
        _ ≤ Xs P α t f := hf
        _ ≤ |Xs P α t f| := le_abs_self _
    exact pow_le_pow_left₀ (by positivity) this pe
  have hxM : 0 < (x * M) ^ pe := by positivity
  have hreal : P.real {f | (x * M) ^ pe ≤ |Xs P α t f| ^ pe} ≤ (1 / x) ^ (2 * 40) := by
    have h := hmk.trans (E.sizes t h1 hT).1
    rw [← le_div_iff₀' hxM] at h
    refine h.trans (le_of_eq ?_)
    rw [mul_pow, show (2 * 40 : ℕ) = pe from rfl, div_pow, one_pow]
    field_simp
    rfl
  refine (measure_mono_ae hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hreal

end Law

end TetrominoDeposition.Mix.Edge
