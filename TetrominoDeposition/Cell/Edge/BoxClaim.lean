/-
Le Chen. The edge chord, module 5 (box): the score in a short interval of sites,
E:power-edge-box. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.Edge.Both

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal Nat

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### Intervals of sites and the best path weight over them -/

lemma icc_ne (a : ℤ) (n : ℕ) : (Finset.Icc a (a + n)).Nonempty :=
  Finset.nonempty_Icc.mpr (by omega)

/-- The best window path weight above c over the sites a, …, a + n. -/
def Jmax (t : Time) (c : ℝ) (n : ℕ) (a : ℤ) (G : Film) : ℝ :=
  (Finset.Icc a (a + n)).sup' (icc_ne a n) fun y => pathTop t G y - c

lemma Jmax_meas (t : Time) (c : ℝ) (n : ℕ) (a : ℤ) : Measurable (Jmax t c n a) := by
  have e : Jmax t c n a = (Finset.Icc a (a + n)).sup' (icc_ne a n)
      (fun y G => pathTop t G y - c) := by
    funext G; simp only [Jmax, Finset.sup'_apply]
  rw [e]
  exact Finset.measurable_sup' _ fun y _ => (pathTop_meas t y).sub_const _

lemma le_Jmax (t : Time) (c : ℝ) (n : ℕ) {a y : ℤ} (hy : y ∈ Finset.Icc a (a + n))
    (G : Film) : pathTop t G y - c ≤ Jmax t c n a G :=
  Finset.le_sup' (fun y => pathTop t G y - c) hy

lemma Jmax_roll {f : Film} (hf : readyFilm f) (t : Time) (c : ℝ) (n : ℕ) (k a : ℤ) :
    Jmax t c n (a + k) (early t (roll k f)) = Jmax t c n a (early t f) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun y hy => ?_
    have e := pathTop_roll_early hf t k (y - k)
    rw [sub_add_cancel] at e
    rw [e]
    refine le_Jmax t c n ?_ _
    simp only [Finset.mem_Icc] at hy ⊢; constructor <;> omega
  · refine Finset.sup'_le _ _ fun y hy => ?_
    rw [← pathTop_roll_early hf t k y]
    refine le_Jmax t c n ?_ _
    simp only [Finset.mem_Icc] at hy ⊢; constructor <;> omega

/-- The interval of one site. -/
lemma sup'_icc_zero {β : Type*} [LinearOrder β] (a : ℤ) (F : ℤ → β) :
    (Finset.Icc a (a + ((0:ℕ):ℤ))).sup' (icc_ne a 0) F = F a := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun y hy => ?_
    simp only [Finset.mem_Icc, Nat.cast_zero, add_zero] at hy
    rw [show y = a by omega]
  · exact Finset.le_sup' F (by simp)

/-! ### The success event of a window -/

/-- Some path of the window ends in the interval a, …, a + n, starts at least D to its
right and has weight at least C. -/
def Sset (t : Time) (D C : ℝ) (n : ℕ) (a : ℤ) : Set Film :=
  {G | ∃ y ∈ Finset.Icc a (a + n), ∃ x q : ℤ, (y : ℝ) + D ≤ x ∧
    probe (initialWindow t) x y q (tape G) ∧ C ≤ q}

/-- Its indicator. -/
def Sind (t : Time) (D C : ℝ) (n : ℕ) (a : ℤ) (G : Film) : ℝ := (Sset t D C n a).indicator 1 G

lemma Sset_meas (t : Time) (D C : ℝ) (n : ℕ) (a : ℤ) : MeasurableSet (Sset t D C n a) := by
  have e : Sset t D C n a = ⋃ y ∈ Finset.Icc a (a + n), ⋃ x : ℤ, ⋃ q : ℤ,
      ({_G : Film | (y : ℝ) + D ≤ x ∧ C ≤ q} ∩ {G | probe (initialWindow t) x y q (tape G)}) := by
    ext G
    simp only [Sset, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    constructor
    · rintro ⟨y, hy, x, q, h1, h2, h3⟩; exact ⟨y, hy, x, q, ⟨h1, h3⟩, h2⟩
    · rintro ⟨y, hy, x, q, ⟨h1, h3⟩, h2⟩; exact ⟨y, hy, x, q, h1, h2, h3⟩
  rw [e]
  exact Finset.measurableSet_biUnion _ fun y _ =>
    MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun q =>
      (MeasurableSet.const _).inter (probe_film_meas _ _ _ _)

lemma Sind_meas (t : Time) (D C : ℝ) (n : ℕ) (a : ℤ) : Measurable (Sind t D C n a) :=
  measurable_const.indicator (Sset_meas t D C n a)

lemma probe_roll_early {f : Film} (hf : readyFilm f) (t : Time) (k x y q : ℤ) :
    probe (initialWindow t) (x + k) (y + k) q (tape (early t (roll k f))) ↔
      probe (initialWindow t) x y q (tape (early t f)) := by
  rw [← roll_early, ← excerpt_zero']; exact shift_probe hf 0 t k x y q

lemma probe_early_iff {f : Film} (hf : readyFilm f) (t : Time) (x y q : ℤ) :
    probe (initialWindow t) x y q (tape (early t f)) ↔
      (q : WithBot ℤ) ≤ passage (frames f) f.val.2 0 t x y := by
  rw [← excerpt_zero', probe_excerpt hf, zero_add]

lemma Sind_roll {f : Film} (hf : readyFilm f) (t : Time) (D C : ℝ) (n : ℕ) (k a : ℤ) :
    Sind t D C n (a + k) (early t (roll k f)) = Sind t D C n a (early t f) := by
  have hiff : early t (roll k f) ∈ Sset t D C n (a + k) ↔ early t f ∈ Sset t D C n a := by
    constructor
    · rintro ⟨y, hy, x, q, hxy, hp, hq⟩
      refine ⟨y - k, ?_, x - k, q, ?_, ?_, hq⟩
      · simp only [Finset.mem_Icc] at hy ⊢; constructor <;> omega
      · push_cast; linarith
      · have h := (probe_roll_early hf t k (x - k) (y - k) q).mp
        rw [sub_add_cancel, sub_add_cancel] at h
        exact h hp
    · rintro ⟨y, hy, x, q, hxy, hp, hq⟩
      refine ⟨y + k, ?_, x + k, q, ?_, (probe_roll_early hf t k x y q).mpr hp, hq⟩
      · simp only [Finset.mem_Icc] at hy ⊢; constructor <;> omega
      · push_cast; linarith
  classical
  unfold Sind
  simp only [Set.indicator_apply, hiff, Pi.one_apply]

lemma Sind_nonneg (t : Time) (D C : ℝ) (n : ℕ) (a : ℤ) (G : Film) : 0 ≤ Sind t D C n a G :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) G

lemma Sind_le_one (t : Time) (D C : ℝ) (n : ℕ) (a : ℤ) (G : Film) : Sind t D C n a G ≤ 1 := by
  unfold Sind
  by_cases h : G ∈ Sset t D C n a
  · rw [Set.indicator_of_mem h]; rfl
  · rw [Set.indicator_of_notMem h]; exact zero_le_one

lemma Sind_eq_one {t : Time} {D C : ℝ} {n : ℕ} {a : ℤ} {G : Film} (h : G ∈ Sset t D C n a) :
    Sind t D C n a G = 1 := by
  unfold Sind; rw [Set.indicator_of_mem h]; rfl

/-! ### Laws of translated window functionals, and rows -/

section Laws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ρf : Measure Film} [IsProbabilityMeasure ρf] {α : unitInterval} {g : Ω → Film}

/-- A window functional indexed by the left end of an interval and covariant under rolls has
the same law at every left end and in every window. -/
lemma fam_map (hcρ : MarkedClocks α ρf frames flags) (hg : MeasurePreserving g P ρf)
    {t : Time} {Fm : ℤ → Film → ℝ} (hm : ∀ a, Measurable (Fm a))
    (hroll : ∀ f, readyFilm f → ∀ k a, Fm (a + k) (early t (roll k f)) = Fm a (early t f))
    (a a' : ℤ) (m : ℕ) :
    P.map (fun ω => Fm a' (excerpt (cut t m) t (g ω))) = ρf.map (fun f => Fm a (early t f)) := by
  obtain ⟨k, rfl⟩ : ∃ k, a' = a + k := ⟨a' - a, by ring⟩
  have h1 : (fun ω => Fm (a + k) (excerpt (cut t m) t (g ω))) =
      (Fm (a + k) ∘ excerpt (cut t m) t) ∘ g := rfl
  rw [h1, ← Measure.map_map ((hm _).comp (excerpt_meas _ _)) hg.measurable, hg.map_eq,
    ← Measure.map_map (hm _) (excerpt_meas _ _), excerpt_law hcρ, pastLaw,
    Measure.map_map (hm _) (early_meas t)]
  have hae : (fun f => Fm a (early t f)) =ᵐ[ρf] (Fm (a + k) ∘ early t) ∘ roll k :=
    (film_ready hcρ).mono fun f hf => (hroll f hf k a).symm
  rw [Measure.map_congr hae, ← Measure.map_map ((hm _).comp (early_meas t)) (roll_meas k),
    (roll_mp hcρ k).map_eq]

lemma integral_fam (hcρ : MarkedClocks α ρf frames flags) (hg : MeasurePreserving g P ρf)
    {t : Time} {Fm : ℤ → Film → ℝ} (hm : ∀ a, Measurable (Fm a))
    (hroll : ∀ f, readyFilm f → ∀ k a, Fm (a + k) (early t (roll k f)) = Fm a (early t f))
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (a a' : ℤ) (m : ℕ) :
    ∫ ω, Φ (Fm a' (excerpt (cut t m) t (g ω))) ∂P = ∫ ω, Φ (Fm a (early t (g ω))) ∂P := by
  have hA : ∀ b m', AEMeasurable (fun ω => Fm b (excerpt (cut t m') t (g ω))) P := fun b m' =>
    ((hm b).comp ((excerpt_meas _ _).comp hg.measurable)).aemeasurable
  have e0 : ∀ ω, early t (g ω) = excerpt (cut t 0) t (g ω) := fun ω => (excerpt_zero t (g ω)).symm
  simp only [e0]
  rw [← integral_map (hA a' m) hΦ.aestronglyMeasurable,
    ← integral_map (hA a 0) hΦ.aestronglyMeasurable,
    fam_map hcρ hg hm hroll a a' m, fam_map hcρ hg hm hroll a a 0]

/-- Rows built from one functional per row, on the time-reversed windows. -/
def rowOf (g : Ω → Film) (t : Time) (k : ℕ) (H : ℕ → ℤ → Film → ℝ) (i : ℕ) (j : ℤ)
    (ω : Ω) : ℝ :=
  H i j (excerpt (cut t (rev k i)) t (g ω))

lemma rowOf_meas (hg : Measurable g) (t : Time) (k : ℕ) {H : ℕ → ℤ → Film → ℝ}
    (hH : ∀ i j, Measurable (H i j)) (i : ℕ) (j : ℤ) : Measurable (rowOf g t k H i j) :=
  (hH i j).comp ((excerpt_meas _ _).comp hg)

theorem rowOf_indep (hcρ : MarkedClocks α ρf frames flags) (hg : MeasurePreserving g P ρf)
    (t : Time) (k : ℕ) {H : ℕ → ℤ → Film → ℝ} (hH : ∀ i j, Measurable (H i j)) :
    iIndepFun (row (rowOf g t k H)) P := by
  have hm : ∀ i, Measurable fun (G : Film) (j : ℤ) => H i j G :=
    fun i => Measurable.of_eval fun j => hH i j
  have h1 := ((excerpts_indep hcρ t).precomp (rev_injective k)).comp
    (fun i (G : Film) (j : ℤ) => H i j G) hm
  exact iIndepFun_pullback hg (fun i => (hm i).comp (excerpt_meas _ _)) h1

end Laws

/-! ### Clipping -/

/-- Clipping to [-c, c]. -/
def clipB (c x : ℝ) : ℝ := max (-c) (min x c)

lemma clipB_meas (c : ℝ) : Measurable (clipB c) :=
  measurable_const.max (measurable_id.min measurable_const)

lemma abs_clipB {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |clipB c x| ≤ c := by
  unfold clipB
  refine abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma le_clipB_add {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : x ≤ clipB c x + max (x - c) 0 := by
  unfold clipB
  rcases le_total x c with h | h
  · rw [min_eq_left h]; linarith [le_max_right (-c) x, le_max_right (x - c) 0]
  · rw [min_eq_right h, max_eq_right (by linarith : -c ≤ c), max_eq_left (by linarith : 0 ≤ x - c)]
    linarith

lemma clipB_le (c x : ℝ) : clipB c x ≤ x + max (-x - c) 0 := by
  unfold clipB
  refine max_le ?_ ?_
  · linarith [le_max_left (-x - c) 0]
  · linarith [min_le_left x c, le_max_right (-x - c) 0]

/-! ### Counting the centre lists against an exponential rate -/

lemma lists_small {κ γ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hγ : 0 ≤ γ)
    (hγκ : γ * Real.log (16 / κ) ≤ κ / 4) (k : ℕ) :
    ((signedBall k ⌊γ * k⌋₊).card : ℝ) * Real.exp (-(κ * k)) ≤ Real.exp (-(κ * k) / 2) := by
  set m := ⌊γ * k⌋₊
  have hx : 0 < κ / 4 := by positivity
  have hx1 : κ / 4 ≤ 1 := by linarith
  have hcard : ((signedBall k m).card : ℝ) ≤ (4 / (κ / 4)) ^ m * Real.exp (κ / 4 * k) := by
    have h := card_signedBall_le' k m
    have h' : ((signedBall k m).card : ℝ) ≤ (2:ℝ) ^ m * ((m + k).choose k : ℕ) := by
      exact_mod_cast h
    exact h'.trans (lists_count_le hx hx1 k m)
  have h16 : (4 / (κ / 4)) = 16 / κ := by field_simp; ring
  have hlog : 0 ≤ Real.log (16 / κ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hκ]; linarith)
  have hm : (m : ℝ) ≤ γ * k := Nat.floor_le (by positivity)
  have hpow : (16 / κ) ^ m ≤ Real.exp (κ / 4 * k) := by
    rw [← Real.exp_log (show 0 < 16 / κ by positivity), ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    calc (m:ℝ) * Real.log (16 / κ) ≤ γ * k * Real.log (16 / κ) :=
          mul_le_mul_of_nonneg_right hm hlog
      _ = γ * Real.log (16 / κ) * k := by ring
      _ ≤ κ / 4 * k := mul_le_mul_of_nonneg_right hγκ (Nat.cast_nonneg k)
  rw [h16] at hcard
  calc ((signedBall k m).card : ℝ) * Real.exp (-(κ * k))
      ≤ (16 / κ) ^ m * Real.exp (κ / 4 * k) * Real.exp (-(κ * k)) := by gcongr
    _ ≤ Real.exp (κ / 4 * k) * Real.exp (κ / 4 * k) * Real.exp (-(κ * k)) := by gcongr
    _ = Real.exp (-(κ * k) / 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma exp_half_eventually {κ : ℝ} (hκ : 0 < κ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, Real.exp (-(κ * k) / 2) < δ := by
  have h1 : Tendsto (fun k : ℕ => (-(κ / 2)) * (k:ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
  have h2 := Real.tendsto_exp_atBot.comp h1
  refine (h2.eventually (gt_mem_nhds hδ)).mono fun k hk => ?_
  simp only [Function.comp] at hk
  convert hk using 2; ring

/-! ### The lists of centres and of boxes along a chain -/

/-- The left end of the translate of the interval attached to row i and centre c. -/
def st (a t h : ℝ) (i : ℕ) (c : ℤ) : ℤ := ⌈(i:ℝ) * a * t + h * c - h⌉

/-- Lazy centres of p(k − i) − i a t in units h: few lists, and each window end lies in the
translate of the interval fixed by (i, c_i). -/
lemma centre_list {a h : ℝ} {t : Time} (ha : 0 < a) (ht : 0 < (t:ℝ)) (hh : 0 < h)
    {p : ℕ → ℤ} {k : ℕ} (hpk : p k = 0) {R : ℝ}
    (hR : 3 * (a * t) * ∑ j ∈ range k, |zs a t p j| ≤ h * R) {n : ℕ} (hn : 2 * h + 1 ≤ n) :
    ∃ s ∈ signedBall k ⌊R⌋₊, ∀ i < k,
      p (k - i) ∈ Finset.Icc (st a t h i (listOf s i)) (st a t h i (listOf s i) + n) := by
  set Q : ℕ → ℝ := fun i => (p (k - i) : ℝ) - i * (a * t) with hQdef
  have hQ0 : Q 0 = 0 := by simp [Q, hpk]
  set c := centre h Q
  have hat : 0 < a * t := mul_pos ha ht
  have hdQ : ∀ i < k, |Q (i + 1) - Q i| = a * t * |zs a t p (k - 1 - i)| := by
    intro i hi
    have e1 : k - 1 - i + 1 = k - i := by omega
    have e2 : k - (i + 1) = k - 1 - i := by omega
    have hz : a * t * |zs a t p (k - 1 - i)| = |(p (k - 1 - i) : ℝ) - p (k - i) - a * t| := by
      simp only [zs]; rw [e1, abs_div, abs_of_pos hat]; field_simp
    rw [hz]
    simp only [Q]
    rw [e2]; congr 1; push_cast; ring
  have hsumQ : ∑ i ∈ range k, |Q (i + 1) - Q i| = a * t * ∑ j ∈ range k, |zs a t p j| := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun j => a * t * |zs a t p j|) k]
    exact Finset.sum_congr rfl fun i hi => hdQ i (mem_range.mp hi)
  have hvar := centre_variation hh hQ0 k
  set sv : Fin k → ℤ := fun m => c (m + 1) - c m
  have hc0 : c 0 = 0 := rfl
  have hlist : ∀ i ≤ k, listOf sv i = c i := by
    intro i
    induction i with
    | zero => intro _; simp [listOf_zero, hc0]
    | succ i ih =>
      intro hi
      have e : listOf sv (i + 1) = listOf sv i + ext sv i := by
        simp [listOf, Finset.sum_range_succ]
      rw [e, ih (by omega)]
      simp only [ext, dite_eq_left (show i < k by omega), sv]
      ring
  have hsv : sv ∈ signedBall k ⌊R⌋₊ := by
    apply mem_signedBall_of
    have hsum : ∑ m, |sv m| = ∑ i ∈ range k, |c (i + 1) - c i| :=
      Fin.sum_univ_eq_sum_range (fun i => |c (i + 1) - c i|) k
    have hR' : ((∑ m, |sv m| : ℤ) : ℝ) ≤ R := by
      rw [hsum]; push_cast
      have h2 : h * ∑ i ∈ range k, |((c (i + 1) : ℝ) - c i)| ≤ h * R := by
        calc h * ∑ i ∈ range k, |((c (i + 1) : ℝ) - c i)|
            ≤ 3 * ∑ i ∈ range k, |Q (i + 1) - Q i| := hvar
          _ = 3 * (a * t) * ∑ j ∈ range k, |zs a t p j| := by rw [hsumQ]; ring
          _ ≤ h * R := hR
      exact le_of_mul_le_mul_left h2 hh
    have h0 : (0:ℤ) ≤ ∑ m, |sv m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have e : (((∑ m, |sv m|).toNat : ℕ) : ℝ) = ((∑ m, |sv m| : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    have hnat : (∑ m, |sv m|).toNat ≤ ⌊R⌋₊ := Nat.le_floor (by rw [e]; exact hR')
    omega
  refine ⟨sv, hsv, fun i hi => ?_⟩
  rw [hlist i hi.le]
  have hcl := centre_close (q := Q) hh (by rw [hQ0, abs_zero]; exact hh.le) i
  have hQi : Q i = p (k - i) - i * (a * t) := rfl
  obtain ⟨hl, hu⟩ := abs_le.mp hcl
  simp only [Finset.mem_Icc, st]
  constructor
  · rw [Int.ceil_le]; linarith
  · have hc1 := Int.le_ceil ((i:ℝ) * a * t + h * c i - h)
    have hc2 : (p (k - i) : ℝ) ≤ ((⌈(i:ℝ) * a * t + h * c i - h⌉ + n : ℤ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hc2

/-- The box indices of a depth-bounded chain, time reversed, form a list of variation 21 k. -/
lemma box_list {t : Time} (h1 : 1 ≤ (t:ℝ)) {p : ℕ → ℤ} {k : ℕ} (hpk : p k = 0)
    (hvarR : ∑ j ∈ range k, |(p j : ℝ) - p (j + 1)| ≤ 10 * k * t) :
    ∃ sv ∈ signedBall k (21 * k), ∀ i ≤ k, listOf sv i = p (k - i) / (bw t : ℤ) := by
  set w := bw t
  have hw : 0 < w := bw_pos t
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  set Lst : ℕ → ℤ := fun i => p (k - i) / w
  set sv : Fin k → ℤ := fun m => Lst (m + 1) - Lst m
  have hlist : ∀ i ≤ k, listOf sv i = Lst i := by
    intro i
    induction i with
    | zero => intro _; simp [listOf_zero, Lst, hpk]
    | succ i ih =>
      intro hi
      have e : listOf sv (i + 1) = listOf sv i + ext sv i := by
        simp [listOf, Finset.sum_range_succ]
      rw [e, ih (by omega)]
      simp only [ext, dite_eq_left (show i < k by omega), sv]
      ring
  have hrefl : ∀ F : ℤ → ℤ → ℝ, ∑ i ∈ range k, F (p (k - (i + 1))) (p (k - i)) =
      ∑ j ∈ range k, F (p j) (p (j + 1)) := by
    intro F
    rw [← Finset.sum_range_reflect (fun j => F (p j) (p (j + 1))) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show k - 1 - i = k - (i + 1) by omega, show k - (i + 1) + 1 = k - i by omega]
  refine ⟨sv, ?_, hlist⟩
  apply mem_signedBall_of
  have hsum : ∑ m, |sv m| = ∑ i ∈ range k, |Lst (i + 1) - Lst i| :=
    Fin.sum_univ_eq_sum_range (fun i => |Lst (i + 1) - Lst i|) k
  have hstep : ∀ i ∈ range k, ((w:ℝ) * |Lst (i + 1) - Lst i| : ℝ) ≤
      |(p (k - (i + 1)) : ℝ) - p (k - i)| + w := fun i _ => by
    exact_mod_cast div_sub_div_le hw (p (k - (i + 1))) (p (k - i))
  have hR : (w:ℝ) * ((∑ m, |sv m| : ℤ) : ℝ) ≤ (w:ℝ) * (21 * k) := by
    rw [hsum]; push_cast
    rw [Finset.mul_sum]
    calc ∑ i ∈ range k, (w:ℝ) * |(Lst (i + 1) : ℝ) - Lst i|
        ≤ ∑ i ∈ range k, (|(p (k - (i + 1)) : ℝ) - p (k - i)| + w) :=
          Finset.sum_le_sum fun i hi => by exact_mod_cast hstep i hi
      _ = ∑ j ∈ range k, |(p j : ℝ) - p (j + 1)| + k * w := by
          rw [Finset.sum_add_distrib, hrefl (fun x y => |(x : ℝ) - y|), Finset.sum_const,
            card_range, nsmul_eq_mul]
      _ ≤ 10 * k * t + k * w := by linarith
      _ ≤ 10 * k * (2 * w) + k * w := by
          have := le_two_bw h1; have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
      _ = (w:ℝ) * (21 * k) := by ring
  have h21 : ((∑ m, |sv m| : ℤ) : ℝ) ≤ 21 * k := le_of_mul_le_mul_left hR hwR
  have : (∑ m, |sv m| : ℤ) ≤ 21 * k := by exact_mod_cast h21
  exact_mod_cast this

/-! ### The upper tails over three neighbouring boxes -/

/-- The largest b-weight over the boxes j − 1, j, j + 1. -/
def H3 (t : Time) (v0 M : ℝ) (j : ℤ) (G : Film) : ℝ :=
  max (max (Hb t v0 M (j - 1) G) (Hb t v0 M j G)) (Hb t v0 M (j + 1) G)

lemma H3_meas (t : Time) (v0 M : ℝ) (j : ℤ) : Measurable (H3 t v0 M j) :=
  ((Hb_meas t v0 M _).max (Hb_meas t v0 M _)).max (Hb_meas t v0 M _)

lemma le_H3 (t : Time) (v0 M : ℝ) {j d : ℤ} (hd : |d| ≤ 1) (G : Film) :
    Hb t v0 M (j + d) G ≤ H3 t v0 M j G := by
  obtain ⟨h1, h2⟩ := abs_le.mp hd
  obtain rfl | rfl | rfl : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  · rw [← sub_eq_add_neg]; exact le_max_of_le_left (le_max_left _ _)
  · rw [add_zero]; exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_right _ _

/-- An interval shorter than a box lies in the three boxes around any of its sites. -/
lemma Jmax_le_H3 {t : Time} {v0 M : ℝ} (hM : 0 < M) {n : ℕ}
    (hnw : n < bw t) {a y : ℤ} (hy : y ∈ Finset.Icc a (a + n)) (G : Film) :
    Jmax t (t * v0) n a G / M ≤ H3 t v0 M (y / (bw t : ℤ)) G := by
  obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup' (icc_ne a n)
    (fun y => pathTop t G y - t * v0)
  have hJ : Jmax t (t * v0) n a G = pathTop t G z - t * v0 := he
  have hw : 0 < bw t := bw_pos t
  have hd := div_sub_div_le hw z y
  have hzy : |z - y| ≤ n := by
    simp only [Finset.mem_Icc] at hy hz; rw [abs_le]; constructor <;> omega
  have hnw' : (n : ℤ) < bw t := by exact_mod_cast hnw
  have hd1 : |z / (bw t : ℤ) - y / (bw t : ℤ)| ≤ 1 := by
    by_contra hc
    rw [not_le] at hc
    have := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ |z / (bw t : ℤ) - y / (bw t : ℤ)| by omega)
      (show (0:ℤ) ≤ bw t by omega)
    linarith
  have hb := le_boxSup t (pathTop t) G z
  have hHb : Jmax t (t * v0) n a G / M ≤ Hb t v0 M (z / (bw t : ℤ)) G := by
    rw [hJ]; unfold Hb
    exact div_le_div_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) hM.le
  have e : z / (bw t : ℤ) = y / (bw t : ℤ) + (z / (bw t : ℤ) - y / (bw t : ℤ)) := by ring
  rw [e] at hHb
  exact hHb.trans (le_H3 t v0 M hd1 G)

/-! ### The rows of the two box lines -/

/-- The rows of the first box line: the clipped interval weight at the translate fixed by
the row and the centre. -/
def Wmean (t : Time) (v0 M Bc a h : ℝ) (n : ℕ) (i : ℕ) (c : ℤ) (G : Film) : ℝ :=
  clipB Bc (Jmax t (t * v0) n (st a t h i c) G / M)

/-- The rows of the discarded upper tails. -/
def Wtail (t : Time) (v0 M Bc : ℝ) (_i : ℕ) (j : ℤ) (G : Film) : ℝ :=
  max (H3 t v0 M j G - Bc) 0

/-- The rows of the second box line: success indicators at the translate fixed by the row and
the centre, recentred at 397/400. -/
def Wreach (t : Time) (D C a h : ℝ) (n : ℕ) (i : ℕ) (c : ℤ) (G : Film) : ℝ :=
  Sind t D C n (st a t h i c) G - 397 / 400

/-! ### The pathwise contradictions -/

/-- First box line, pathwise: on E:power-edge-both, with the upper tails small and every centre
list below −μk/2, the sum of the b_j is too small. -/
lemma mean_path {f : Film} (hf : readyFilm f) {t : Time} (h1 : 1 ≤ (t:ℝ)) {k : ℕ}
    {v0 M a L ε C₀ ρ ξ Bc μ γ : ℝ} (hM : 0 < M) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ : ρ < 1 / 16)
    (hB : 0 ≤ Bc) (hn : 2 * (ρ * t / 8) + 1 ≤ ⌊ρ * t⌋₊)
    (hγ : 3 * (a * t) * ((C₀ + 3) * k / L) ≤ ρ * t / 8 * (γ * k))
    (hnum : -(μ * k) / 2 + ξ * k / 8 < -(2 * ε * k))
    (hboth : bothEvent (frames f) (marks (flags f)) t v0 M a L ε C₀ k)
    (htail : maxSum (rowOf id t k (Wtail t v0 M Bc)) k (21 * k) f ≤ ξ * k / 8)
    (hH : ∀ s ∈ signedBall k ⌊γ * k⌋₊, ∑ i ∈ range k,
      rowOf id t k (Wmean t v0 M Bc a (ρ * t / 8) ⌊ρ * t⌋₊) i (listOf s i) f < -(μ * k) / 2) :
    False := by
  obtain ⟨p, q, hpk, hwin, hvar, -, -, hsum, -, hzabs⟩ := hboth
  have ht0 : 0 < (t:ℝ) := by linarith
  have hh0 : 0 < ρ * t / 8 := by positivity
  have hR : 3 * (a * t) * ∑ j ∈ range k, |zs a t p j| ≤ ρ * t / 8 * (γ * k) :=
    le_trans (mul_le_mul_of_nonneg_left hzabs (by positivity)) hγ
  obtain ⟨s, hs, hmem⟩ := centre_list ha ht0 hh0 hpk hR hn
  obtain ⟨sv, hsv, hlist⟩ := box_list h1 hpk hvar
  have hW := hH s hs
  have hT : ∑ i ∈ range k, rowOf id t k (Wtail t v0 M Bc) i (listOf sv i) f ≤ ξ * k / 8 :=
    (Finset.le_sup' (fun s => ∑ i ∈ range k, rowOf id t k (Wtail t v0 M Bc) i (listOf s i) f)
      hsv).trans htail
  have hnw : ⌊ρ * t⌋₊ < bw t := by
    have h2 := le_two_bw h1
    have h3 : (⌊ρ * t⌋₊ : ℝ) ≤ ρ * t := Nat.floor_le (by positivity)
    have : (⌊ρ * t⌋₊ : ℝ) < bw t := by nlinarith
    exact_mod_cast this
  have hpt : ∀ i ∈ range k, bs t v0 M q (k - 1 - i) ≤
      rowOf id t k (Wmean t v0 M Bc a (ρ * t / 8) ⌊ρ * t⌋₊) i (listOf s i) f +
        rowOf id t k (Wtail t v0 M Bc) i (listOf sv i) f := by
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
    have hX2 := Jmax_le_H3 (v0 := v0) hM hnw hy (excerpt (cut t (k - 1 - i)) t f)
    rw [hj1] at hX2
    have hX3 : max (Jmax t (t * v0) ⌊ρ * t⌋₊ (st a t (ρ * t / 8) i (listOf s i))
        (excerpt (cut t (k - 1 - i)) t f) / M - Bc) 0 ≤
        max (H3 t v0 M (p (k - i) / (bw t : ℤ)) (excerpt (cut t (k - 1 - i)) t f) - Bc) 0 :=
      max_le_max (by linarith) le_rfl
    show bs t v0 M q (k - 1 - i) ≤ clipB Bc (Jmax t (t * v0) ⌊ρ * t⌋₊
        (st a t (ρ * t / 8) i (listOf s i)) (excerpt (cut t (rev k i)) t f) / M) +
      max (H3 t v0 M (listOf sv i) (excerpt (cut t (rev k i)) t f) - Bc) 0
    rw [hrev, hlist i hi'.le]
    linarith
  have hsum' : ∑ j ∈ range k, bs t v0 M q j = ∑ i ∈ range k, bs t v0 M q (k - 1 - i) :=
    (Finset.sum_range_reflect (bs t v0 M q) k).symm
  have hle := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hle
  linarith

/-- Second box line, pathwise: on E:power-edge-both, some centre list has at least
k − k/200 successful windows, so its recentred indicator sum is at least −k/800. -/
lemma reach_path {f : Film} (hf : readyFilm f) {t : Time} (h1 : 1 ≤ (t:ℝ)) {k : ℕ}
    {v0 M a L ε C₀ ρ Cr γ D : ℝ} (hM : 0 < M) (ha : 0 < a) (hρ0 : 0 < ρ)
    (hn : 2 * (ρ * t / 8) + 1 ≤ ⌊ρ * t⌋₊)
    (hγ : 3 * (a * t) * ((C₀ + 3) * k / L) ≤ ρ * t / 8 * (γ * k))
    (hCr : 0 < Cr) (hfail : (C₀ + 2) / Cr + 10 * (C₀ + 3) / L ≤ 1 / 200)
    (hD : D ≤ 9 / 10 * (a * t))
    (hboth : bothEvent (frames f) (marks (flags f)) t v0 M a L ε C₀ k) :
    ∃ s ∈ signedBall k ⌊γ * k⌋₊, -(1 / 400 * k) / 2 ≤ ∑ i ∈ range k,
      rowOf id t k (Wreach t D (t * v0 - Cr * M) a (ρ * t / 8) ⌊ρ * t⌋₊) i (listOf s i) f := by
  obtain ⟨p, q, hpk, hwin, -, -, -, -, hneg, hzabs⟩ := hboth
  have ht0 : 0 < (t:ℝ) := by linarith
  have hh0 : 0 < ρ * t / 8 := by positivity
  have hat : 0 < a * t := mul_pos ha ht0
  have hR : 3 * (a * t) * ∑ j ∈ range k, |zs a t p j| ≤ ρ * t / 8 * (γ * k) :=
    le_trans (mul_le_mul_of_nonneg_left hzabs (by positivity)) hγ
  obtain ⟨s, hs, hmem⟩ := centre_list ha ht0 hh0 hpk hR hn
  refine ⟨s, hs, ?_⟩
  set Fb : ℕ → ℝ := fun j => if bs t v0 M q j < -Cr then 1 else 0 with hFbdef
  set Fz : ℕ → ℝ := fun j => if zs a t p j < -(1 / 10) then 1 else 0 with hFzdef
  have hpt : ∀ i ∈ range k, 3 / 400 - Fb (k - 1 - i) - Fz (k - 1 - i) ≤
      rowOf id t k (Wreach t D (t * v0 - Cr * M) a (ρ * t / 8) ⌊ρ * t⌋₊) i (listOf s i) f := by
    intro i hi
    have hi' := mem_range.mp hi
    have hrev : rev k i = k - 1 - i := by simp only [rev, ite_eq_left hi']
    have hj1 : k - 1 - i + 1 = k - i := by omega
    show _ ≤ Sind t D (t * v0 - Cr * M) ⌊ρ * t⌋₊ (st a t (ρ * t / 8) i (listOf s i))
      (excerpt (cut t (rev k i)) t f) - 397 / 400
    rw [hrev]
    have hS0 := Sind_nonneg t D (t * v0 - Cr * M) ⌊ρ * t⌋₊ (st a t (ρ * t / 8) i (listOf s i))
      (excerpt (cut t (k - 1 - i)) t f)
    have hFb0 : 0 ≤ Fb (k - 1 - i) := by simp only [Fb]; split_ifs <;> norm_num
    have hFz0 : 0 ≤ Fz (k - 1 - i) := by simp only [Fz]; split_ifs <;> norm_num
    by_cases hb : bs t v0 M q (k - 1 - i) < -Cr
    · have : Fb (k - 1 - i) = 1 := ite_eq_left hb
      linarith
    by_cases hz : zs a t p (k - 1 - i) < -(1 / 10)
    · have : Fz (k - 1 - i) = 1 := ite_eq_left hz
      linarith
    have hFb : Fb (k - 1 - i) = 0 := ite_eq_right hb
    have hFz : Fz (k - 1 - i) = 0 := ite_eq_right hz
    have hwj : passage (frames f) f.val.2 (cut t (k - 1 - i)) (cut t (k - 1 - i) + t)
        (p (k - 1 - i)) (p (k - 1 - i + 1)) = ↑(q (k - 1 - i)) := by
      rw [flags_marks f, ← cut_succ']; exact hwin _ (by omega)
    have hmemS : excerpt (cut t (k - 1 - i)) t f ∈
        Sset t D (t * v0 - Cr * M) ⌊ρ * t⌋₊ (st a t (ρ * t / 8) i (listOf s i)) := by
      refine ⟨p (k - 1 - i + 1), ?_, p (k - 1 - i), q (k - 1 - i), ?_,
        (probe_excerpt hf _ _ _ _ _).mpr (le_of_eq hwj.symm), ?_⟩
      · rw [hj1]; exact hmem i hi'
      · rw [not_lt] at hz
        unfold zs at hz
        rw [le_div_iff₀ hat] at hz
        linarith
      · rw [not_lt] at hb
        unfold bs at hb
        rw [le_div_iff₀ hM] at hb
        linarith
    rw [Sind_eq_one hmemS, hFb, hFz]; norm_num
  have hle := Finset.sum_le_sum hpt
  have hcb : ∑ i ∈ range k, Fb (k - 1 - i) =
      (((range k).filter fun j => bs t v0 M q j < -Cr).card : ℝ) := by
    rw [Finset.sum_range_reflect Fb k]; simp only [Fb]; rw [Finset.sum_boole]
  have hcz : ∑ i ∈ range k, Fz (k - 1 - i) =
      (((range k).filter fun j => zs a t p j < -(1 / 10)).card : ℝ) := by
    rw [Finset.sum_range_reflect Fz k]; simp only [Fz]; rw [Finset.sum_boole]
  have hb1 := count_below_le (b := bs t v0 M q) (k := k) (C := Cr)
  have hz1 := count_below_le (b := zs a t p) (k := k) (C := 1 / 10)
  have hzabs' : ∑ j ∈ range k, max (-zs a t p j) 0 ≤ ∑ j ∈ range k, |zs a t p j| :=
    Finset.sum_le_sum fun j _ => max_le (neg_le_abs _) (abs_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcb, hcz] at hle
  simp only [Finset.sum_const, card_range, nsmul_eq_mul] at hle
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hcb' : (((range k).filter fun j => bs t v0 M q j < -Cr).card : ℝ) ≤ (C₀ + 2) * k / Cr := by
    rw [le_div_iff₀ hCr]; linarith
  have hfk : (C₀ + 2) * k / Cr + 10 * ((C₀ + 3) * k / L) ≤ k / 200 := by
    have e : (C₀ + 2) * k / Cr + 10 * ((C₀ + 3) * k / L) =
        ((C₀ + 2) / Cr + 10 * (C₀ + 3) / L) * k := by ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right hfail hk0]
  linarith

/-! ### Integrability and the negative part at one site -/

section Omega

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma flat_aemeas (hc : MarkedClocks α P N B) (t : Time) (y : ℤ) :
    AEMeasurable (flat N B t y) P :=
  lineScore_ae (cell_inputs hc) y (initialWindow t) .output 0

lemma flat_pow_int (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (t : Time) (y : ℤ) :
    Integrable (fun ω => |flat N B t y ω - t * velocity P N (marks ∘ B) 0| ^ pe) P := by
  obtain ⟨-, -, hm⟩ := flat_moment hc hα
  obtain ⟨Cb, hCb⟩ := hm t
  obtain ⟨G, hGi, -, hGd⟩ := hCb t le_rfl y
  refine hGi.mono' ((continuous_abs.measurable.comp_aemeasurable
    ((flat_aemeas hc t y).sub_const _)).pow_const pe).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hGd ω

lemma abs_le_one_add_pow (x : ℝ) : |x| ≤ 1 + |x| ^ pe := by
  rcases le_total |x| 1 with h | h
  · have := pow_nonneg (abs_nonneg x) pe; linarith
  · have := le_self_pow₀ h (show pe ≠ 0 by norm_num [pe]); linarith

lemma flat_int (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (t : Time) (y : ℤ) :
    Integrable (fun ω => flat N B t y ω - t * velocity P N (marks ∘ B) 0) P :=
  ((integrable_const 1).add (flat_pow_int hc hα t y)).mono'
    ((flat_aemeas hc t y).sub_const _).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_le_one_add_pow _)

/-- The maximum of the flat score over an interval of sites is integrable. -/
lemma imax_int (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (t : Time) (a : ℤ) (n : ℕ) :
    Integrable (fun ω => (Finset.Icc a (a + n)).sup' (icc_ne a n)
      (fun y => flat N B t y ω - t * velocity P N (marks ∘ B) 0)) P := by
  set v0 := velocity P N (marks ∘ B) 0
  have hint : Integrable (fun ω => ∑ y ∈ Finset.Icc a (a + n), |flat N B t y ω - t * v0|) P :=
    integrable_finsetSum _ fun y _ => (flat_int hc hα t y).abs
  refine hint.mono' (aemeasurable_sup' (icc_ne a n) (F := fun y ω => flat N B t y ω - t * v0)
    fun y _ => (flat_aemeas hc t y).sub_const _).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' (icc_ne a n)
    (fun y => flat N B t y ω - t * v0)
  rw [Real.norm_eq_abs, he]
  exact Finset.single_le_sum (f := fun y => |flat N B t y ω - t * v0|)
    (fun y _ => abs_nonneg _) hy

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma Jmax_early {f : Film} (hf : readyFilm f) {ω : Ω} (ht : tape f = (N ω, marks (B ω)))
    (t : Time) (c : ℝ) (n : ℕ) (a : ℤ) :
    Jmax t c n a (early t f) = (Finset.Icc a (a + n)).sup' (icc_ne a n)
      (fun y => flat N B t y ω - c) := by
  have hfr : frames f = N ω := congrArg Prod.fst ht
  have hv2 : f.val.2 = marks (B ω) := congrArg Prod.snd ht
  unfold Jmax
  refine Finset.sup'_congr _ rfl fun y _ => ?_
  rw [pathTop_early hf, hfr, hv2]
  rfl

lemma max_sub_le_pow {y c : ℝ} (hy : 0 ≤ y) (hc : 1 ≤ c) : max (y - c) 0 ≤ y ^ pe / c ^ 79 := by
  have hc0 : 0 < c := by linarith
  rcases le_total y c with h | h
  · rw [max_eq_right (by linarith)]; positivity
  · have hyc : 1 ≤ y / c := by rw [le_div_iff₀ hc0]; linarith
    have hp : 1 ≤ (y / c) ^ 79 := one_le_pow₀ hyc
    have e : y ^ pe / c ^ 79 = y * (y / c) ^ 79 := by simp only [pe]; field_simp
    rw [e, max_le_iff]; constructor <;> nlinarith

/-- The negative part at one site, clipped at c: its mean is at most 1/c. -/
lemma neg_part (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    {ρf : Measure Film} [IsProbabilityMeasure ρf] (hcρ : MarkedClocks α ρf frames flags)
    {g : Ω → Film} (hg : MeasurePreserving g P ρf)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) {t : Time} {T : ℝ}
    (h1 : 1 ≤ (t:ℝ)) (htT : (t:ℝ) ≤ T) (a : ℤ) {c : ℝ} (hc1 : 1 ≤ c) :
    Integrable (fun ω => max ((t * velocity P N (marks ∘ B) 0 - flat N B t a ω) /
      Mr P N B (velocity P N (marks ∘ B) 0) T t - c) 0) P ∧
    ∫ ω, max ((t * velocity P N (marks ∘ B) 0 - flat N B t a ω) /
      Mr P N B (velocity P N (marks ∘ B) 0) T t - c) 0 ∂P ≤ 1 / c := by
  set v0 := velocity P N (marks ∘ B) 0
  set M := Mr P N B v0 T t
  have hM : 0 < M := Mr_pos (by linarith)
  have hc0 : 0 < c := by linarith
  set Y : Ω → ℝ := fun ω => max (t * v0 - flat N B t a ω) 0 with hYdef
  have hYp : Integrable (fun ω => |Y ω| ^ pe) P := by
    refine (flat_pow_int hc hα t a).mono' ((continuous_abs.measurable.comp_aemeasurable
      (((flat_aemeas hc t a).const_sub _).max aemeasurable_const)).pow_const
        pe).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ pe
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by rw [abs_sub_comm]; exact le_abs_self _) (abs_nonneg _)
  have hready : ∀ᵐ ω ∂P, readyFilm (g ω) := hg.quasiMeasurePreserving.ae (film_ready hcρ)
  set Φ : ℝ → ℝ := fun x => |max (-x) 0| ^ pe with hΦdef
  have hΦ : Measurable Φ :=
    ((continuous_abs.comp (continuous_neg.max continuous_const)).pow pe).measurable
  have hA : ∀ b : ℤ, (fun ω => Φ (Jmax t (t * v0) 0 b (early t (g ω)))) =ᵐ[P]
      fun ω => |max (t * v0 - flat N B t b ω) 0| ^ pe := by
    intro b
    filter_upwards [htape, hready] with ω ht hr
    rw [Jmax_early hr ht, sup'_icc_zero]
    simp only [Φ, neg_sub]
  have e := integral_fam hcρ hg (Fm := Jmax t (t * v0) 0) (fun b => Jmax_meas t _ 0 b)
    (fun f hf k b => Jmax_roll hf t _ 0 k b) hΦ 0 a 0
  simp only [excerpt_zero] at e
  have hmom0 : ∫ ω, |Yr N B v0 t ω| ^ pe ∂P ≤ M ^ pe := by
    have h := (pnorm_le_Mr hc hα h1 htT).2
    rw [Real.toNNReal_coe] at h
    exact moment_le_of_pnorm_le h
  have hmom : ∫ ω, |Y ω| ^ pe ∂P ≤ M ^ pe := by
    calc ∫ ω, |Y ω| ^ pe ∂P = ∫ ω, Φ (Jmax t (t * v0) 0 a (early t (g ω))) ∂P :=
          integral_congr_ae (hA a).symm
      _ = ∫ ω, Φ (Jmax t (t * v0) 0 0 (early t (g ω))) ∂P := e
      _ = ∫ ω, |Yr N B v0 t ω| ^ pe ∂P := integral_congr_ae (hA 0)
      _ ≤ M ^ pe := hmom0
  have hbd : ∀ ω, max ((t * v0 - flat N B t a ω) / M - c) 0 ≤ |Y ω| ^ pe / M ^ pe / c ^ 79 := by
    intro ω
    have hY0 : 0 ≤ Y ω := le_max_right _ _
    have h2 : (t * v0 - flat N B t a ω) / M ≤ Y ω / M :=
      div_le_div_of_nonneg_right (le_max_left _ _) hM.le
    have h3 := max_sub_le_pow (div_nonneg hY0 hM.le) hc1
    rw [div_pow, abs_of_nonneg hY0] at *
    exact (max_le_max (by linarith) le_rfl).trans h3
  have hint : Integrable (fun ω => |Y ω| ^ pe / M ^ pe / c ^ 79) P :=
    (hYp.div_const _).div_const _
  have hI : Integrable (fun ω => max ((t * v0 - flat N B t a ω) / M - c) 0) P :=
    hint.mono' (((((flat_aemeas hc t a).const_sub _).div_const _).sub_const _).max
      aemeasurable_const).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact hbd ω)
  refine ⟨hI, ?_⟩
  calc ∫ ω, max ((t * v0 - flat N B t a ω) / M - c) 0 ∂P
      ≤ ∫ ω, |Y ω| ^ pe / M ^ pe / c ^ 79 ∂P := integral_mono hI hint hbd
    _ = (∫ ω, |Y ω| ^ pe ∂P) / M ^ pe / c ^ 79 := by rw [integral_div, integral_div]
    _ ≤ M ^ pe / M ^ pe / c ^ 79 := by gcongr
    _ = 1 / c ^ 79 := by rw [div_self (by positivity)]
    _ ≤ 1 / c := one_div_le_one_div_of_le hc0 (le_self_pow₀ hc1 (by norm_num))

/-- The tails of the three-box rows: (2/c)/x at exponent 40. -/
lemma Ht_tail (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    {ρf : Measure Film} [IsProbabilityMeasure ρf] (hcρ : MarkedClocks α ρf frames flags)
    {g : Ω → Film} (hg : MeasurePreserving g P ρf)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) {t : Time} {T : ℝ}
    (h1 : 1 ≤ (t:ℝ)) (htT : (t:ℝ) ≤ T) {c : ℝ} (hc0 : 0 < c) (k i : ℕ) (j : ℤ) {x : ℝ}
    (hx : 0 < x) :
    P {ω | x < rowOf g t k (Wtail t (velocity P N (marks ∘ B) 0)
      (Mr P N B (velocity P N (marks ∘ B) 0) T t) c) i j ω} ≤
      ENNReal.ofReal ((2 / c / x) ^ (2 * 20)) := by
  set v0 := velocity P N (marks ∘ B) 0
  set M := Mr P N B v0 T t
  set Z := Zb g t v0 M k i
  have hsub : {ω | x < rowOf g t k (Wtail t v0 M c) i j ω} ⊆
      ({ω | x + c < Z (j - 1) ω} ∪ {ω | x + c < Z j ω}) ∪ {ω | x + c < Z (j + 1) ω} := by
    intro ω hω
    have hω' : x < max (H3 t v0 M j (excerpt (cut t (rev k i)) t (g ω)) - c) 0 := hω
    have h3 : x + c < H3 t v0 M j (excerpt (cut t (rev k i)) t (g ω)) := by
      rcases le_total (H3 t v0 M j (excerpt (cut t (rev k i)) t (g ω)) - c) 0 with h0 | h0
      · rw [max_eq_right h0] at hω'; linarith
      · rw [max_eq_left h0] at hω'; linarith
    unfold H3 at h3
    rcases lt_max_iff.mp h3 with h | h
    · rcases lt_max_iff.mp h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have ht := fun j' => Zb_tail hc hα hcρ hg htape h1 htT k i j' (x := x + c) (by linarith)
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
  calc P {ω | x < rowOf g t k (Wtail t v0 M c) i j ω}
      ≤ P {ω | x + c < Z (j - 1) ω} + P {ω | x + c < Z j ω} + P {ω | x + c < Z (j + 1) ω} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e :=
        add_le_add (add_le_add (ht _) (ht _)) (ht _)
    _ = ENNReal.ofReal (3 * e) := e3
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end Omega

/-! ### E:power-edge-box -/

section BoxLines

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

omit [IsProbabilityMeasure P] in
lemma centre_rate {a ρ γ L C₀ : ℝ} {t : Time} {k : ℕ} (hρ0 : 0 < ρ) (hγ0 : 0 < γ) (hL0 : 0 < L)
    (hL : 24 * a * (C₀ + 3) ≤ ρ * γ * L) (ht0 : 0 < (t:ℝ)) :
    3 * (a * t) * ((C₀ + 3) * k / L) ≤ ρ * t / 8 * (γ * k) := by
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : 3 * (a * t) * ((C₀ + 3) * k / L) = (24 * a * (C₀ + 3)) * (t * k) / (8 * L) := by
    field_simp; ring
  have e2 : ρ * t / 8 * (γ * k) = (ρ * γ * L) * (t * k) / (8 * L) := by
    field_simp
  rw [e1, e2]
  gcongr

omit [IsProbabilityMeasure P] in
lemma floor_room {ρ : ℝ} {t : Time} (hρt : 4 ≤ ρ * t) : 2 * (ρ * t / 8) + 1 ≤ (⌊ρ * t⌋₊ : ℝ) := by
  have := Nat.lt_floor_add_one (ρ * t); linarith

lemma null_tape (hc : MarkedClocks α P N B) {g : Ω → Film}
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) :
    P.real {ω | ¬ (tape (g ω) = (N ω, marks (B ω)) ∧ good (N ω) ∧ exactDepth (N ω))} = 0 := by
  have hae : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω)) ∧ good (N ω) ∧ exactDepth (N ω) := by
    filter_upwards [htape, search_event (cell_inputs hc).1] with ω h1 h2
    exact ⟨h1, h2⟩
  rw [measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]

/-- E:power-edge-box, first line. Under the edge profile v(u) = v0 + α|u|, for 0 < ρ < 1/16
and 0 < ξ < 1, for all t ≥ t₀ (uniformly in the horizon T ≥ t and in the interval), the
maximum over an interval of ⌊ρ t⌋ + 1 sites of f_t(y) − t v0 is integrable and has mean at
least −ξ M_t. -/
theorem box_mean (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|)
    {ρ ξ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 16) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ t₀ : ℝ, ∀ t : Time, t₀ ≤ t → ∀ T : ℝ, (t:ℝ) ≤ T → ∀ a : ℤ,
      Integrable (fun ω => (Finset.Icc a (a + ⌊ρ * t⌋₊)).sup' (icc_ne a _)
        (fun y => flat N B t y ω - t * velocity P N (marks ∘ B) 0)) P ∧
      -(ξ * Mr P N B (velocity P N (marks ∘ B) 0) T t) ≤
        ∫ ω, (Finset.Icc a (a + ⌊ρ * t⌋₊)).sup' (icc_ne a _)
          (fun y => flat N B t y ω - t * velocity P N (marks ∘ B) 0) ∂P := by
  obtain ⟨ρf, hρf, hcρ, g, hg, htape⟩ := build_model hc
  set v0 := velocity P N (marks ∘ B) 0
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
  set L := max 1 (24 * α * (C₀ + 3) / (ρ * γ)) with hLdef
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : 24 * α * (C₀ + 3) ≤ ρ * γ * L := by
    have := le_max_right 1 (24 * α * (C₀ + 3) / (ρ * γ))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  set ε := ξ / 10 with hεdef
  obtain ⟨t₁, ht₁⟩ := edge_both hc hα hedge hL1 (show 0 < ε by positivity)
    (show ε ≤ 1 by linarith)
  refine ⟨max t₁ (max 1 (4 / ρ)), fun t ht T hT a => ?_⟩
  have ht1 : t₁ ≤ t := (le_max_left _ _).trans ht
  have h1 : 1 ≤ (t:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htρ : 4 / ρ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have ht0 : (0:ℝ) < t := by linarith
  have hρt : 4 ≤ ρ * t := by rw [div_le_iff₀ hρ0] at htρ; linarith
  set n := ⌊ρ * t⌋₊ with hndef
  set M := Mr P N B v0 T t with hMdef
  have hM : 0 < M := Mr_pos ht0
  have hFi := imax_int hc hα t a n
  refine ⟨hFi, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set F : Ω → ℝ := fun ω => (Finset.Icc a (a + n)).sup' (icc_ne a n)
    (fun y => flat N B t y ω - t * v0) with hFdef
  have hn : 2 * (ρ * t / 8) + 1 ≤ (n : ℝ) := floor_room hρt
  set h := ρ * t / 8 with hhdef
  have hready : ∀ᵐ ω ∂P, readyFilm (g ω) := hg.quasiMeasurePreserving.ae (film_ready hcρ)
  -- the clipped mean
  have hclip : ∫ ω, clipB Bc (F ω / M) ∂P ≤ -μ := by
    have hX : Integrable (fun ω => F ω / M) P := hFi.div_const M
    have hneg := neg_part hc hα hcρ hg htape h1 hT a hB1
    have hP : Integrable (fun ω => max (-(F ω / M) - Bc) 0) P :=
      (hX.neg.sub (integrable_const Bc)).pos_part
    have hCi : Integrable (fun ω => clipB Bc (F ω / M)) P :=
      (integrable_const Bc).mono'
        ((clipB_meas Bc).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_clipB hB0.le _)
    have h2 : ∫ ω, max (-(F ω / M) - Bc) 0 ∂P ≤
        ∫ ω, max ((t * v0 - flat N B t a ω) / M - Bc) 0 ∂P := by
      refine integral_mono hP hneg.1 fun ω => max_le_max ?_ le_rfl
      have hle : flat N B t a ω - t * v0 ≤ F ω :=
        Finset.le_sup' (fun y => flat N B t y ω - t * v0)
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have e : -(F ω / M) = (-F ω) / M := by ring
      have : -(F ω / M) ≤ (t * v0 - flat N B t a ω) / M := by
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
  set Wf := Wmean t v0 M Bc α h n with hWfdef
  have hWm : ∀ i c, Measurable (Wf i c) := fun i c =>
    (clipB_meas Bc).comp ((Jmax_meas t _ n _).div_const M)
  have hmean : ∀ (k i : ℕ) (c : ℤ), ∫ ω, rowOf g t k Wf i c ω ∂P ≤ -μ := by
    intro k i c
    have e := integral_fam hcρ hg (Fm := Jmax t (t * v0) n) (fun b => Jmax_meas t _ n b)
      (fun f hf k b => Jmax_roll hf t _ n k b) (Φ := fun x => clipB Bc (x / M))
      ((clipB_meas Bc).comp (measurable_id.div_const M)) a (st α t h i c) (rev k i)
    have hae : (fun ω => clipB Bc (Jmax t (t * v0) n a (early t (g ω)) / M)) =ᵐ[P]
        fun ω => clipB Bc (F ω / M) := by
      filter_upwards [htape, hready] with ω ht hr
      rw [Jmax_early hr ht]
    calc ∫ ω, rowOf g t k Wf i c ω ∂P
        = ∫ ω, clipB Bc (Jmax t (t * v0) n (st α t h i c)
            (excerpt (cut t (rev k i)) t (g ω)) / M) ∂P := rfl
      _ = _ := e
      _ = ∫ ω, clipB Bc (F ω / M) ∂P := integral_congr_ae hae
      _ ≤ -μ := hclip
  have hHk : ∀ k : ℕ, P.real {ω | ∃ s ∈ signedBall k ⌊γ * k⌋₊,
      -(μ * k) / 2 ≤ ∑ i ∈ range k, rowOf g t k Wf i (listOf s i) ω} ≤
        Real.exp (-(κ * k) / 2) := by
    intro k
    refine (lists_hoeffding (rowOf_indep hcρ hg t k hWm) (rowOf_meas hg.measurable t k hWm) hB0
      hμ0.le (fun i j ω => abs_clipB hB0.le _) (hmean k) (signedBall k ⌊γ * k⌋₊)
      (fun s => listOf s) k).trans ?_
    have e : -(k * μ ^ 2) / (8 * Bc ^ 2) = -(κ * k) := by simp only [κ]; ring
    rw [e]
    exact lists_small hκ (by linarith) hγ0.le hγκ k
  -- the rows of the upper tails
  set Wt := Wtail t v0 M Bc with hWtdef
  have hWt : ∀ i j, Measurable (Wt i j) := fun i j =>
    ((H3_meas t v0 M j).sub_const _).max measurable_const
  have hTk : ∀ k : ℕ, 1 ≤ k →
      P.real {ω | ξ * k / 8 < maxSum (rowOf g t k Wt) k (21 * k) ω} ≤ 1 / 16 := by
    intro k hk
    have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
    refine (maxSum_markov (rowOf_indep hcρ hg t k hWt) (rowOf_meas hg.measurable t k hWt)
      (fun i j ω => show 0 ≤ max _ 0 from le_max_right _ _) (q := 20) (by norm_num)
      (b := 2 / Bc) (by positivity)
      (fun x hx i j => Ht_tail hc hα hcρ hg htape h1 hT hB0 k i j hx) (c := 21) le_rfl
      (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h5 : 2 * lc / Bc ≤ ξ / 128 := by
      rw [div_le_iff₀ hB0]; rw [div_le_iff₀ hξ0] at hBl; nlinarith
    have e : (1 + 12 * listConst 21) * (2 / Bc) * k = (2 * lc / Bc) * k := by
      simp only [lc]; ring
    rw [e]; nlinarith
  -- one large k
  obtain ⟨k, hkb, hk1, hke⟩ := ((ht₁ t ht1 T hT).and ((eventually_ge_atTop 1).and
    (exp_half_eventually hκ (show (0:ℝ) < 1 / 16 by norm_num)))).exists
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have hγ' := centre_rate (a := α) (C₀ := C₀) (k := k) hρ0 hγ0 (by linarith) hL ht0
  have hnum : -(μ * k) / 2 + ξ * k / 8 < -(2 * ε * k) := by
    simp only [μ, ε]; nlinarith [mul_pos hξ0 (show (0:ℝ) < k by linarith)]
  set S := {ω | bothEvent (N ω) (marks (B ω)) t v0 M α L ε C₀ k} with hSdef
  set E1 := {ω | ξ * k / 8 < maxSum (rowOf g t k Wt) k (21 * k) ω} with hE1def
  set E2 := {ω | ∃ s ∈ signedBall k ⌊γ * k⌋₊,
    -(μ * k) / 2 ≤ ∑ i ∈ range k, rowOf g t k Wf i (listOf s i) ω} with hE2def
  set E3 := {ω | ¬ (tape (g ω) = (N ω, marks (B ω)) ∧ good (N ω) ∧ exactDepth (N ω))}
    with hE3def
  have hsub : S ⊆ E1 ∪ E2 ∪ E3 := by
    intro ω hω
    by_contra hn'
    simp only [Set.mem_union, not_or] at hn'
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn'
    have hn1 : ¬ (ξ * k / 8 < maxSum (rowOf g t k Wt) k (21 * k) ω) := hn1
    have hn2 : ¬ (∃ s ∈ signedBall k ⌊γ * k⌋₊,
        -(μ * k) / 2 ≤ ∑ i ∈ range k, rowOf g t k Wf i (listOf s i) ω) := hn2
    have hn3 : ¬ ¬ (tape (g ω) = (N ω, marks (B ω)) ∧ good (N ω) ∧ exactDepth (N ω)) := hn3
    obtain ⟨htp, hgd, hed⟩ := not_not.mp hn3
    have hfr : frames (g ω) = N ω := congrArg Prod.fst htp
    have hmk : marks (flags (g ω)) = marks (B ω) :=
      (flags_marks (g ω)).symm.trans (congrArg Prod.snd htp)
    have hf : readyFilm (g ω) := ⟨by rw [hfr]; exact hgd, by rw [hfr]; exact hed⟩
    have hω' : bothEvent (frames (g ω)) (marks (flags (g ω))) t v0 M α L ε C₀ k := by
      rw [hfr, hmk]; exact hω
    have hH : ∀ s ∈ signedBall k ⌊γ * k⌋₊,
        ∑ i ∈ range k, rowOf g t k Wf i (listOf s i) ω < -(μ * k) / 2 := fun s hs =>
      not_le.mp fun h' => hn2 ⟨s, hs, h'⟩
    exact mean_path hf h1 hM hα hρ0 hρ hB0.le hn hγ' hnum hω' (not_lt.mp hn1) hH
  have hc' := measureReal_mono (μ := P) hsub (measure_ne_top _ _)
  have u1 := measureReal_union_le (μ := P) (E1 ∪ E2) E3
  have u2 := measureReal_union_le (μ := P) E1 E2
  have hE3 : P.real E3 = 0 := null_tape hc htape
  have hE1 := hTk k hk1
  have hE2 := hHk k
  linarith

/-- E:power-edge-box, second line, in physical units (reach speed α, so the book's
x ≥ y + 0.9 r is x ≥ y + 0.9 α t). For 0 < ρ < 1/16 there are C_ρ > 0 and t₀ such that for
all t ≥ t₀ (uniformly in the horizon T ≥ t and in the interval), with probability at least
0.99 some path over [0, t] ends in the interval at a site y, starts at a site x ≥ y + 0.9 α t,
and has weight at least t v0 − C_ρ M_t. -/
theorem box_reach (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 16) :
    ∃ Cρ t₀ : ℝ, 0 < Cρ ∧ ∀ t : Time, t₀ ≤ t → ∀ T : ℝ, (t:ℝ) ≤ T → ∀ a : ℤ,
      (0.99 : ℝ) ≤ P.real {ω | ∃ y ∈ Finset.Icc a (a + ⌊ρ * t⌋₊), ∃ x q : ℤ,
        (y : ℝ) + 0.9 * α * t ≤ x ∧ passage (N ω) (marks (B ω)) 0 t x y = ↑q ∧
        (t:ℝ) * velocity P N (marks ∘ B) 0 - Cρ * Mr P N B (velocity P N (marks ∘ B) 0) T t ≤
          q} := by
  obtain ⟨ρf, hρf, hcρ, g, hg, htape⟩ := build_model hc
  set v0 := velocity P N (marks ∘ B) 0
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
  set L := max (4000 * (C₀ + 3)) (24 * α * (C₀ + 3) / (ρ * γ)) with hLdef
  have hL4 : 4000 * (C₀ + 3) ≤ L := le_max_left _ _
  have hL1 : 1 ≤ L := le_trans (by linarith) hL4
  have hL0 : 0 < L := by linarith
  have hL : 24 * α * (C₀ + 3) ≤ ρ * γ * L := by
    have := le_max_right (4000 * (C₀ + 3)) (24 * α * (C₀ + 3) / (ρ * γ))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hfail : (C₀ + 2) / Cr + 10 * (C₀ + 3) / L ≤ 1 / 200 := by
    have e1 : (C₀ + 2) / Cr = 1 / 400 := by
      simp only [Cr]; field_simp
    have e2 : 10 * (C₀ + 3) / L ≤ 1 / 400 := by rw [div_le_iff₀ hL0]; linarith
    rw [e1]; linarith
  obtain ⟨t₁, ht₁⟩ := edge_both hc hα hedge hL1 one_pos le_rfl
  refine ⟨Cr, max t₁ (max 1 (4 / ρ)), hCr, fun t ht T hT a => ?_⟩
  have ht1 : t₁ ≤ t := (le_max_left _ _).trans ht
  have h1 : 1 ≤ (t:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htρ : 4 / ρ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have ht0 : (0:ℝ) < t := by linarith
  have hρt : 4 ≤ ρ * t := by rw [div_le_iff₀ hρ0] at htρ; linarith
  set n := ⌊ρ * t⌋₊ with hndef
  set M := Mr P N B v0 T t with hMdef
  have hM : 0 < M := Mr_pos ht0
  have hn : 2 * (ρ * t / 8) + 1 ≤ (n : ℝ) := floor_room hρt
  by_contra hlt
  rw [not_le, show (0.99 : ℝ) = 99 / 100 by norm_num] at hlt
  set D : ℝ := 0.9 * α * t with hDdef
  have hD : D ≤ 9 / 10 * (α * t) :=
    le_of_eq (show (0.9 : ℝ) * α * t = 9 / 10 * (α * t) by norm_num; ring)
  set Cq : ℝ := t * v0 - Cr * M with hCqdef
  set h := ρ * t / 8 with hhdef
  have hready : ∀ᵐ ω ∂P, readyFilm (g ω) := hg.quasiMeasurePreserving.ae (film_ready hcρ)
  -- the success probability at the interval itself
  have hS : P.real {ω | early t (g ω) ∈ Sset t D Cq n a} < 99 / 100 := by
    have hae : {ω | early t (g ω) ∈ Sset t D Cq n a} =ᵐ[P]
        {ω | ∃ y ∈ Finset.Icc a (a + n), ∃ x q : ℤ, (y : ℝ) + D ≤ x ∧
          passage (N ω) (marks (B ω)) 0 t x y = ↑q ∧ Cq ≤ q} := by
      filter_upwards [htape, hready] with ω ht hr
      have hfr : frames (g ω) = N ω := congrArg Prod.fst ht
      have hv2 : (g ω).val.2 = marks (B ω) := congrArg Prod.snd ht
      constructor
      · rintro ⟨y, hy, x, q, hxy, hp, hq⟩
        rw [probe_early_iff hr, hfr, hv2] at hp
        obtain ⟨q', hq'⟩ := WithBot.ne_bot_iff_exists.mp
          (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hp))
        refine ⟨y, hy, x, q', hxy, hq'.symm, ?_⟩
        rw [← hq', WithBot.coe_le_coe] at hp
        have : (q : ℝ) ≤ q' := by exact_mod_cast hp
        linarith
      · rintro ⟨y, hy, x, q, hxy, hp, hq⟩
        exact ⟨y, hy, x, q, hxy,
          (probe_early_iff hr t x y q).mpr (le_of_eq (by rw [hfr, hv2, hp])), hq⟩
    rw [measureReal_congr hae]
    exact hlt
  -- the rows of centre lists
  set Wf := Wreach t D Cq α h n with hWfdef
  have hWm : ∀ i c, Measurable (Wf i c) := fun i c => (Sind_meas t D Cq n _).sub_const _
  have hmean : ∀ (k i : ℕ) (c : ℤ), ∫ ω, rowOf g t k Wf i c ω ∂P ≤ -μ := by
    intro k i c
    have e := integral_fam hcρ hg (Fm := Sind t D Cq n) (fun b => Sind_meas t D Cq n b)
      (fun f hf k b => Sind_roll hf t D Cq n k b) (Φ := fun x => x - 397 / 400)
      (measurable_id.sub_const _) a (st α t h i c) (rev k i)
    have hI : Integrable (fun ω => Sind t D Cq n a (early t (g ω))) P :=
      (integrable_const 1).mono' ((Sind_meas t D Cq n a).comp
        ((early_meas t).comp hg.measurable)).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Sind_nonneg _ _ _ _ _ _)]
          exact Sind_le_one _ _ _ _ _ _)
    have hind : ∫ ω, Sind t D Cq n a (early t (g ω)) ∂P =
        P.real {ω | early t (g ω) ∈ Sset t D Cq n a} := by
      classical
      have e2 : (fun ω => Sind t D Cq n a (early t (g ω))) =
          {ω | early t (g ω) ∈ Sset t D Cq n a}.indicator 1 := by
        funext ω; simp only [Sind, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      rw [e2, integral_indicator_one (s := {ω | early t (g ω) ∈ Sset t D Cq n a})
        ((early_meas t).comp hg.measurable (Sset_meas t D Cq n a))]
    calc ∫ ω, rowOf g t k Wf i c ω ∂P
        = ∫ ω, (Sind t D Cq n (st α t h i c) (excerpt (cut t (rev k i)) t (g ω)) - 397 / 400)
            ∂P := rfl
      _ = ∫ ω, (Sind t D Cq n a (early t (g ω)) - 397 / 400) ∂P := e
      _ = P.real {ω | early t (g ω) ∈ Sset t D Cq n a} - 397 / 400 := by
          rw [integral_sub hI (integrable_const _), hind, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
      _ ≤ -μ := by simp only [μ]; linarith
  have hWb : ∀ (k i : ℕ) (j : ℤ) (ω : Ω), |rowOf g t k Wf i j ω| ≤ 1 := by
    intro k i j ω
    have h0 := Sind_nonneg t D Cq n (st α t h i j) (excerpt (cut t (rev k i)) t (g ω))
    have h1' := Sind_le_one t D Cq n (st α t h i j) (excerpt (cut t (rev k i)) t (g ω))
    show |Sind t D Cq n (st α t h i j) (excerpt (cut t (rev k i)) t (g ω)) - 397 / 400| ≤ 1
    rw [abs_le]; constructor <;> linarith
  have hHk : ∀ k : ℕ, P.real {ω | ∃ s ∈ signedBall k ⌊γ * k⌋₊,
      -(μ * k) / 2 ≤ ∑ i ∈ range k, rowOf g t k Wf i (listOf s i) ω} ≤
        Real.exp (-(κ * k) / 2) := by
    intro k
    refine (lists_hoeffding (rowOf_indep hcρ hg t k hWm) (rowOf_meas hg.measurable t k hWm)
      one_pos hμ0.le (hWb k) (hmean k) (signedBall k ⌊γ * k⌋₊) (fun s => listOf s) k).trans ?_
    have e : -(k * μ ^ 2) / (8 * 1 ^ 2) = -(κ * k) := by simp only [κ]; ring
    rw [e]
    exact lists_small hκ (by linarith) hγ0.le hγκ k
  -- one large k
  obtain ⟨k, hkb, hk1, hke⟩ := ((ht₁ t ht1 T hT).and ((eventually_ge_atTop 1).and
    (exp_half_eventually hκ (show (0:ℝ) < 1 / 16 by norm_num)))).exists
  have hγ' := centre_rate (a := α) (C₀ := C₀) (k := k) hρ0 hγ0 hL0 hL ht0
  set S := {ω | bothEvent (N ω) (marks (B ω)) t v0 M α L 1 C₀ k} with hSdef
  set E2 := {ω | ∃ s ∈ signedBall k ⌊γ * k⌋₊,
    -(μ * k) / 2 ≤ ∑ i ∈ range k, rowOf g t k Wf i (listOf s i) ω} with hE2def
  set E3 := {ω | ¬ (tape (g ω) = (N ω, marks (B ω)) ∧ good (N ω) ∧ exactDepth (N ω))}
    with hE3def
  have hsub : S ⊆ E2 ∪ E3 := by
    intro ω hω
    by_cases h3 : ω ∈ E3
    · exact Or.inr h3
    left
    have h3' : ¬ ¬ (tape (g ω) = (N ω, marks (B ω)) ∧ good (N ω) ∧ exactDepth (N ω)) := h3
    obtain ⟨htp, hgd, hed⟩ := not_not.mp h3'
    have hfr : frames (g ω) = N ω := congrArg Prod.fst htp
    have hmk : marks (flags (g ω)) = marks (B ω) :=
      (flags_marks (g ω)).symm.trans (congrArg Prod.snd htp)
    have hf : readyFilm (g ω) := ⟨by rw [hfr]; exact hgd, by rw [hfr]; exact hed⟩
    have hω' : bothEvent (frames (g ω)) (marks (flags (g ω))) t v0 M α L 1 C₀ k := by
      rw [hfr, hmk]; exact hω
    obtain ⟨s, hs, hsum⟩ := reach_path hf h1 hM hα hρ0 hn hγ' hCr hfail hD hω'
    show ∃ s ∈ signedBall k ⌊γ * k⌋₊, _
    exact ⟨s, hs, hsum⟩
  have hc' := measureReal_mono (μ := P) hsub (measure_ne_top _ _)
  have u1 := measureReal_union_le (μ := P) E2 E3
  have hE3 : P.real E3 = 0 := null_tape hc htape
  have hE2 := hHk k
  linarith

end BoxLines

end TetrominoDeposition.Cell.Edge
