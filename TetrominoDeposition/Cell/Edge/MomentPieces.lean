/-
Le Chen. The edge chord, module 12 (moments), part 3: the pieces of X_r (Book, Chapter 14).
Split [0, r], r = m t, into m windows of length t.

(1) On ready films outside the reach event, X_r ≤ Σ_{i<m} W_i, where W_i is the positive excess
of window i above t v over the box |z| ≤ n (`Xr_le_pieces`).
(2) The W_i are independent (`Wp_indep`, `Wp_indep_div`), each with the law of the box maximum
of the profile at time t (`Wp_map`, `Wp_integral`).
(3) Size: the box |z| ≤ n is covered by nbox n ⌊t⌋ translates of the box of X_t
(`boxMax_cover`, `boxMax_moment`), so E(W_i/M_r)^80 ≤ 9 m · m^{−5} when n ≤ 4 m t
(`Wp_size`).
(4) The factorization hypothesis of `pieces_small` for independent pieces (`fac_of_indep`,
`Wp_fac`).
(5) The exceptional event: E X_r^80 ≤ E(Σ W_i)^80 + E[X_r^80; B] (`Xr_split`) and, by
Cauchy–Schwarz with `Xr_high`, E[X_r^80; B] ≤ √(4 C (2r+1)(1+r)^160 ρ(B)) (`Xr_bad`).
The in-probability inputs are not used here.
-/
module

public import TetrominoDeposition.Cell.Edge.MomentSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

/-! ### Boxes of integers -/

lemma abs_le_of_mem_box {y : ℤ} {a : ℕ} (h : y ∈ Icc (-(a:ℤ)) a) : |(y:ℝ)| ≤ a := by
  obtain ⟨h1, h2⟩ := mem_Icc.mp h
  rw [abs_le]
  constructor
  · have := (Int.cast_le (R := ℝ)).mpr h1; push_cast at this; exact this
  · exact_mod_cast h2

lemma mem_box_of_abs_le {y : ℤ} {a : ℕ} (h : |(y:ℝ)| ≤ a) : y ∈ Icc (-(a:ℤ)) a := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact mem_Icc.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma card_box (n : ℕ) : (Icc (-(n:ℤ)) n).card = 2 * n + 1 := by
  rw [Int.card_Icc]; omega

lemma le_boxF {s : Time} {v : ℝ} {n : ℕ} {g : ℤ → ℝ} {y : ℤ} (hy : |(y:ℝ)| ≤ n) :
    g y - s * v ≤ boxF s v n g :=
  (le_max_left _ _).trans (Finset.le_sup' (fun x => max (g x - s * v) 0) (mem_box_of_abs_le hy))

lemma boxF_nonneg (s : Time) (v : ℝ) (n : ℕ) (g : ℤ → ℝ) : 0 ≤ boxF s v n g :=
  (le_max_right _ _).trans (Finset.le_sup' (fun x => max (g x - s * v) 0)
    (show (0:ℤ) ∈ Icc (-(n:ℤ)) n by simp))

/-! ### (3) Covering a box by translates -/

/-- Centre of the j-th box of radius a covering |y| ≤ n. -/
def ctr (n a : ℕ) (j : ℕ) : ℤ := -(n:ℤ) + a + j * (2 * a + 1)

/-- The number of boxes of radius a covering |y| ≤ n. -/
def nbox (n a : ℕ) : ℕ := 2 * n / (2 * a + 1) + 1

lemma nbox_ne (n a : ℕ) : (range (nbox n a)).Nonempty := ⟨0, by simp [nbox]⟩

lemma boxF_cover (s : Time) (v : ℝ) (n a : ℕ) (g : ℤ → ℝ) :
    boxF s v n g ≤ (range (nbox n a)).sup' (nbox_ne n a)
      (fun j => boxF s v a (fun y => g (y + ctr n a j))) := by
  refine Finset.sup'_le _ _ fun y hy => ?_
  obtain ⟨h1, h2⟩ := mem_Icc.mp hy
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = 2 * a + 1 := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hdm := Int.mul_ediv_add_emod (y + n) w
  have hu0 := Int.emod_nonneg (y + n) hw0.ne'
  have hu1 := Int.emod_lt_of_pos (y + n) hw0
  have hq0 : 0 ≤ (y + n) / w := Int.ediv_nonneg (by linarith) hw0.le
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = (y + n) / w := ⟨((y + n) / w).toNat, Int.toNat_of_nonneg hq0⟩
  have hjm : j ∈ range (nbox n a) := by
    have hle : ((j * (2 * a + 1) : ℕ) : ℤ) ≤ ((2 * n : ℕ) : ℤ) := by
      push_cast
      rw [hj, ← hw]
      nlinarith
    have hle' : j * (2 * a + 1) ≤ 2 * n := by exact_mod_cast hle
    have := (Nat.le_div_iff_mul_le (by positivity)).mpr hle'
    simp only [nbox, mem_range]; omega
  have hd : |((y - ctr n a j : ℤ) : ℝ)| ≤ a := by
    have e : y - ctr n a j = (y + n) % w - a := by
      simp only [ctr]; rw [hj, ← hw]; linarith
    have h3 : -(a:ℤ) ≤ y - ctr n a j := by rw [e]; linarith
    have h4 : y - ctr n a j ≤ a := by rw [e]; linarith
    exact abs_le_of_mem_box (mem_Icc.mpr ⟨h3, h4⟩)
  refine le_trans ?_ (Finset.le_sup' (fun j => boxF s v a (fun y => g (y + ctr n a j))) hjm)
  refine max_le ?_ (boxF_nonneg _ _ _ _)
  have h := le_boxF (s := s) (v := v) (g := fun y => g (y + ctr n a j)) hd
  simp only [sub_add_cancel] at h
  exact h

lemma pow_sup'_le_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {F : ι → ℝ}
    (hF : ∀ i ∈ s, 0 ≤ F i) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ s.sup' hs F) (p : ℕ) :
    x ^ p ≤ ∑ i ∈ s, F i ^ p := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hs F
  rw [he] at hx
  exact (pow_le_pow_left₀ hx0 hx p).trans
    (Finset.single_le_sum (f := fun i => F i ^ p) (fun j hj => pow_nonneg (hF j hj) p) hi)

section Film

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma boxMax_eq (s : Time) (v : ℝ) (n : ℕ) (f : Film) :
    boxMax s v n 0 f = boxF s v n (fun y => prof s y f) := by
  simp only [boxMax, add_zero]

/-- (3) The box of radius n at centre 0 is covered by translates of radius a. -/
lemma boxMax_cover (s : Time) (v : ℝ) (n a : ℕ) (f : Film) :
    boxMax s v n 0 f ≤ (range (nbox n a)).sup' (nbox_ne n a)
      (fun j => boxMax s v a (ctr n a j) f) := by
  rw [boxMax_eq]
  exact boxF_cover s v n a _

/-- A translate of a box maximum, read on the rolled film, is the box maximum at 0. -/
lemma boxMax_roll {f : Film} (hf : readyFilm f) (s : Time) (v : ℝ) (a : ℕ) (c : ℤ) :
    boxMax s v a c (roll c f) = boxMax s v a 0 f := by
  rw [boxMax_eq]
  unfold boxMax
  congr 1
  funext y
  exact pathTop_roll_early hf s c y

lemma boxMax_int_shift (hcρ : MarkedClocks α ρ frames flags) (s : Time) (v : ℝ) (a : ℕ)
    (c : ℤ) {p : ℕ} (hint : Integrable (fun f => boxMax s v a 0 f ^ p) ρ) :
    Integrable (fun f => boxMax s v a c f ^ p) ρ := by
  have hm : Measurable fun f => boxMax s v a c f ^ p := (boxMax_meas s v a c).pow_const p
  refine ((roll_mp hcρ c).integrable_comp hm.aestronglyMeasurable).mp ?_
  refine hint.congr ?_
  filter_upwards [film_ready hcρ] with f hf
  simp only [Function.comp, boxMax_roll hf]

/-- (3) E (box maximum of radius n)^p ≤ nbox n a · E (box maximum of radius a)^p. -/
theorem boxMax_moment (hcρ : MarkedClocks α ρ frames flags) (s : Time) (v : ℝ) (n a : ℕ)
    {p : ℕ} (hint : Integrable (fun f => boxMax s v a 0 f ^ p) ρ) :
    Integrable (fun f => boxMax s v n 0 f ^ p) ρ ∧
      ∫ f, boxMax s v n 0 f ^ p ∂ρ ≤ nbox n a * ∫ f, boxMax s v a 0 f ^ p ∂ρ := by
  have hi : ∀ j ∈ range (nbox n a), Integrable (fun f => boxMax s v a (ctr n a j) f ^ p) ρ :=
    fun j _ => boxMax_int_shift hcρ s v a _ hint
  have hS := integrable_finsetSum (range (nbox n a)) hi
  have hpt : ∀ f, boxMax s v n 0 f ^ p ≤ ∑ j ∈ range (nbox n a), boxMax s v a (ctr n a j) f ^ p :=
    fun f => pow_sup'_le_sum (nbox_ne n a) (fun j _ => boxMax_nonneg _ _ _ _ _)
      (boxMax_nonneg _ _ _ _ _) (boxMax_cover s v n a f) p
  have hm : AEStronglyMeasurable (fun f => boxMax s v n 0 f ^ p) ρ :=
    ((boxMax_meas s v n 0).pow_const p).aestronglyMeasurable
  have hI : Integrable (fun f => boxMax s v n 0 f ^ p) ρ :=
    hS.mono' hm (ae_of_all _ fun f => by
      rw [Real.norm_of_nonneg (pow_nonneg (boxMax_nonneg _ _ _ _ _) p)]; exact hpt f)
  refine ⟨hI, (integral_mono hI hS hpt).trans (le_of_eq ?_)⟩
  rw [integral_finsetSum _ hi]
  have e : ∀ j ∈ range (nbox n a), ∫ f, boxMax s v a (ctr n a j) f ^ p ∂ρ =
      ∫ f, boxMax s v a 0 f ^ p ∂ρ := fun j _ =>
    boxMax_shift hcρ s v a _ (Φ := fun x => x ^ p) (measurable_id.pow_const p)
  rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]

lemma nbox_le {n a : ℕ} {m t : ℝ} (ht : 1 ≤ t) (hm : 1 ≤ m) (ha : t - 1 < a)
    (hn : (n:ℝ) ≤ 4 * m * t) : (nbox n a : ℝ) ≤ 9 * m := by
  have hw : (0:ℝ) < 2 * a + 1 := by positivity
  have h1 : ((2 * n / (2 * a + 1) : ℕ) : ℝ) ≤ (2 * n : ℝ) / (2 * a + 1) := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 2 * a + 1)
    push_cast at this; exact this
  have h2 : (2 * n : ℝ) / (2 * a + 1) ≤ 8 * m := by
    rw [div_le_iff₀ hw]; nlinarith
  simp only [nbox]; push_cast
  linarith

/-! ### (1) The pieces -/

/-- The positive excess above t v of window i (the film over [i t, (i+1) t]), maximized over the
box |z| ≤ n. -/
def Wp (t : Time) (v : ℝ) (n : ℕ) (i : ℕ) (f : Film) : ℝ := boxMax t v n 0 (late (cut t i) f)

/-- The same as a function of the excerpt. -/
def Wfun (t : Time) (v : ℝ) (n : ℕ) (g : Film) : ℝ := boxF t v n (fun y => pathTop t g y)

lemma Wfun_meas (t : Time) (v : ℝ) (n : ℕ) : Measurable (Wfun t v n) :=
  (boxF_meas t v n).comp (Measurable.of_eval fun y => pathTop_meas t y)

lemma Wp_eq (t : Time) (v : ℝ) (n i : ℕ) : Wp t v n i = Wfun t v n ∘ excerpt (cut t i) t := by
  funext f
  simp only [Wp, boxMax, add_zero, Function.comp]
  rfl

lemma Wp_meas (t : Time) (v : ℝ) (n i : ℕ) : Measurable (Wp t v n i) :=
  (boxMax_meas t v n 0).comp (late_meas _)

lemma Wp_nonneg (t : Time) (v : ℝ) (n i : ℕ) (f : Film) : 0 ≤ Wp t v n i f :=
  boxMax_nonneg _ _ _ _ _

lemma cut_coe (t : Time) (m : ℕ) : ((cut t m : Time) : ℝ) = m * t := by
  simp [cut]

/-- The reach event: some output |y| ≤ n has an outward reach at least D over some window. -/
def reachEvent (t : Time) (m n : ℕ) (D : ℝ) : Set Film :=
  ⋃ i ∈ range m, reachBad (cut t i) t (Icc (-(n:ℤ)) n) D

/-- (1) The backward chain of upper cuts. -/
theorem piece_chain {f : Film} (hf : readyFilm f) (t : Time) (v : ℝ) {m n : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (hgood : f ∉ reachEvent t m n D) :
    ∀ k, k < m → ∀ y : ℤ, |(y:ℝ)| + k * D ≤ n →
      prof (cut t (k + 1)) y f - cut t (k + 1) * v ≤ ∑ i ∈ range (k + 1), Wp t v n i f := by
  intro k
  induction k with
  | zero =>
    intro _ y hy
    simp only [Nat.cast_zero, zero_mul, add_zero] at hy
    have h1 : cut t (0 + 1) = t := by simp [cut]
    have e : prof (cut t (0 + 1)) y f = prof t (y + 0) (late (cut t 0) f) := by
      rw [h1, add_zero]; simp [cut, late_zero]
    rw [e, h1, sum_range_one]
    show _ ≤ boxF t v n (fun y => prof t (y + 0) (late (cut t 0) f))
    exact le_boxF (g := fun y => prof t (y + 0) (late (cut t 0) f)) hy
  | succ k ih =>
    intro hk y hy
    have hk' : k < m := by omega
    obtain ⟨z, hz, hsplit⟩ := flat_split_le hf (cut t (k + 1)) t y
    have hkD : (0:ℝ) ≤ ((k + 1 : ℕ) : ℝ) * D := by positivity
    have hyn : |(y:ℝ)| ≤ n := by linarith
    have hymem := mem_box_of_abs_le hyn
    have hnot : f ∉ reachBad (cut t (k + 1)) t (Icc (-(n:ℤ)) n) D := fun h =>
      hgood (Set.mem_iUnion₂.mpr ⟨k + 1, mem_range.mpr hk, h⟩)
    obtain ⟨h1, h2⟩ := not_reachBad hnot hymem
    have hzy := reach_abs hf hz h2.le h1.le
    have hz' : |(z:ℝ)| + k * D ≤ n := by
      have h3 : |(z:ℝ)| ≤ |(y:ℝ)| + D := by
        have := abs_sub_abs_le_abs_sub (z:ℝ) y; linarith
      push_cast at hy; linarith
    have hih := ih hk' z hz'
    have hw : pathTop t (excerpt (cut t (k + 1)) t f) y - t * v ≤ Wp t v n (k + 1) f := by
      rw [Wp_eq]
      exact le_boxF (g := fun y => pathTop t (excerpt (cut t (k + 1)) t f) y) hyn
    rw [sum_range_succ, cut_succ' t (k + 1)]
    have e1 : prof (cut t (k + 1) + t) y f =
        pathTop (cut t (k + 1) + t) (early (cut t (k + 1) + t) f) y := rfl
    have e2 : prof (cut t (k + 1)) z f = pathTop (cut t (k + 1)) (early (cut t (k + 1)) f) z :=
      rfl
    rw [e1]
    rw [e2] at hih
    push_cast
    linarith

/-- (1) On a ready film outside the reach event, X_r ≤ Σ_{i<m} W_i, r = m t. -/
theorem Xr_le_pieces {f : Film} (hf : readyFilm f) (t : Time) (v : ℝ) {m n : ℕ} (hm : 1 ≤ m)
    {D : ℝ} (hD : 0 ≤ D) (hn : (⌊((cut t m : Time) : ℝ)⌋₊ : ℝ) + m * D ≤ n)
    (hgood : f ∉ reachEvent t m n D) :
    Xr frames flags v (cut t m) f ≤ ∑ i ∈ range m, Wp t v n i f := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Xr_box hf, boxMax_eq]
  refine Finset.sup'_le _ _ fun y hy => max_le ?_ (sum_nonneg fun i _ => Wp_nonneg _ _ _ _ _)
  have hy' := abs_le_of_mem_box hy
  have hkD : (k : ℝ) * D ≤ ((k + 1 : ℕ) : ℝ) * D := by
    gcongr; linarith
  exact piece_chain hf t v hD hgood k (by omega) y (by linarith)

/-! ### (2) Laws and independence -/

/-- (2) The pieces are independent. -/
theorem Wp_indep (hcρ : MarkedClocks α ρ frames flags) (t : Time) (v : ℝ) (n : ℕ) :
    iIndepFun (fun i => Wp t v n i) ρ := by
  have h := (excerpts_indep hcρ t).comp (fun _ => Wfun t v n) (fun _ => Wfun_meas t v n)
  convert h using 1
  funext i
  exact Wp_eq t v n i

/-- (2) The normalized pieces are independent. -/
theorem Wp_indep_div (hcρ : MarkedClocks α ρ frames flags) (t : Time) (v : ℝ) (n : ℕ)
    (M : ℝ) : iIndepFun (fun i f => Wp t v n i f / M) ρ :=
  (Wp_indep hcρ t v n).comp (fun _ x => x / M) (fun _ => measurable_id.div_const M)

/-- (2) Each piece has the law of the box maximum of the profile at time t. -/
theorem Wp_map (hcρ : MarkedClocks α ρ frames flags) (t : Time) (v : ℝ) (n i : ℕ) :
    ρ.map (Wp t v n i) = ρ.map (boxMax t v n 0) := by
  have h : Wp t v n i = boxMax t v n 0 ∘ late (cut t i) := rfl
  rw [h, ← Measure.map_map (boxMax_meas t v n 0) (late_meas _), (late_mp hcρ _).map_eq]

lemma Wp_integral (hcρ : MarkedClocks α ρ frames flags) (t : Time) (v : ℝ) (n i : ℕ)
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    ∫ f, Φ (Wp t v n i f) ∂ρ = ∫ f, Φ (boxMax t v n 0 f) ∂ρ :=
  mp_integral (late_mp hcρ _) (g := fun g => Φ (boxMax t v n 0 g)) (hΦ.comp (boxMax_meas t v n 0))

lemma Wp_int (hcρ : MarkedClocks α ρ frames flags) (t : Time) (v : ℝ) (n i : ℕ) {p : ℕ}
    (hint : Integrable (fun f => boxMax t v n 0 f ^ p) ρ) :
    Integrable (fun f => Wp t v n i f ^ p) ρ :=
  (late_mp hcρ (cut t i)).integrable_comp_of_integrable (g := fun f => boxMax t v n 0 f ^ p) hint

lemma sum_pow_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : ℕ → Ω → ℝ} {p : ℕ}
    (h0 : ∀ i ω, 0 ≤ w i ω) (hm : ∀ i, Measurable (w i))
    (hi : ∀ i, Integrable (fun ω => w i ω ^ p) μ) (hp : 1 ≤ p) :
    ∀ m, Integrable (fun ω => (∑ i ∈ range m, w i ω) ^ p) μ := by
  intro m
  induction m with
  | zero =>
    have e : (fun ω => (∑ i ∈ range 0, w i ω) ^ p) = fun _ => (0:ℝ) := by
      funext ω; simp [zero_pow (show p ≠ 0 by omega)]
    rw [e]; exact integrable_zero _ _ _
  | succ m ih =>
    have e : (fun ω => (∑ i ∈ range (m + 1), w i ω) ^ p) =
        fun ω => ((∑ i ∈ range m, w i ω) + w m ω) ^ p := by
      funext ω; rw [sum_range_succ]
    rw [e]
    exact int_add_pow (fun ω => sum_nonneg fun i _ => h0 i ω) (h0 m)
      (Finset.measurable_fun_sum _ fun i _ => hm i) (hm m) ih (hi m)

/-! ### (4) The factorization hypothesis -/

/-- (4) Independent pieces factorize against the sum of the earlier pieces. -/
theorem fac_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ℕ → Ω → ℝ} (hind : iIndepFun F μ) (hm : ∀ i, Measurable (F i)) (j : ℕ) (q k : ℕ) :
    ∫ ω, (∑ i ∈ range j, F i ω) ^ q * F j ω ^ k ∂μ =
      (∫ ω, (∑ i ∈ range j, F i ω) ^ q ∂μ) * ∫ ω, F j ω ^ k ∂μ := by
  have hI := hind.indepFun_finsetSum_of_notMem hm (s := range j) (i := j) (by simp)
  have hq : Measurable fun x : ℝ => x ^ q := (continuous_pow q).measurable
  have hk : Measurable fun x : ℝ => x ^ k := (continuous_pow k).measurable
  have hI2 := hI.comp hq hk
  have hS : Measurable (∑ i ∈ range j, F i) := by
    have h0 := Finset.measurable_sum (range j) fun i _ => hm i
    convert h0 using 1
    funext ω; simp
  have h := hI2.integral_fun_mul_eq_mul_integral (hq.comp hS).aestronglyMeasurable
    (hk.comp (hm j)).aestronglyMeasurable
  simp only [Function.comp, Finset.sum_apply] at h
  exact h

/-- (4) The factorization hypothesis of `pieces_small` for the normalized pieces. -/
theorem Wp_fac (hcρ : MarkedClocks α ρ frames flags) (t : Time) (v : ℝ) (n : ℕ) (M : ℝ)
    (p : ℕ) : ∀ j k, ∫ f, (∑ i ∈ range j, Wp t v n i f / M) ^ (p - k) * (Wp t v n j f / M) ^ k ∂ρ =
      (∫ f, (∑ i ∈ range j, Wp t v n i f / M) ^ (p - k) ∂ρ) * ∫ f, (Wp t v n j f / M) ^ k ∂ρ :=
  fun j k => fac_of_indep (F := fun i f => Wp t v n i f / M) (Wp_indep_div hcρ t v n M)
    (fun i => (Wp_meas t v n i).div_const M) j (p - k) k

/-! ### (3) The size of a piece -/

omit [IsProbabilityMeasure ρ] in
lemma Mr_pow (T : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T x ^ pe =
      Kh ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T ^ pe * x ^ 5 := by
  have e : (x ^ ae) ^ pe = x ^ 5 := by
    rw [← Real.rpow_mul_natCast hx]
    have : ae * (pe : ℝ) = (5 : ℕ) := by norm_num [ae, pe]
    rw [this, Real.rpow_natCast]
  rw [Mr, mul_pow, e]

omit [IsProbabilityMeasure ρ] in
lemma Mr_pos' (T : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T x := by
  have hK : 1 ≤ Kh ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T := le_max_left _ _
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos hx _)

/-- The 80th moment of X_t on the film is integrable. -/
lemma Xr_int (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (t : Time) :
    Integrable (fun f => Xr frames flags (velocity ρ frames (marks ∘ flags) 0) t f ^ pe) ρ := by
  obtain ⟨C, -, h⟩ := Xr_high hcρ hα
  refine ((integrable_const (1:ℝ)).add (h t).1).mono'
    ((Xr_film_aemeas hcρ _ t).pow_const pe).aestronglyMeasurable (ae_of_all _ fun f => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (Xr_nonneg _ _ _) _)]
  exact pow_le_one_add_pow (Xr_nonneg _ _ _) (by norm_num [pe])

lemma boxX_int (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (t : Time) :
    Integrable (fun f => boxMax t (velocity ρ frames (marks ∘ flags) 0) ⌊(t:ℝ)⌋₊ 0 f ^ pe) ρ := by
  refine (Xr_int hcρ hα t).congr ?_
  filter_upwards [film_ready hcρ] with f hf
  rw [Xr_box hf]

lemma boxX_moment (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {T : ℝ} {t : Time}
    (h1 : 1 ≤ (t:ℝ)) (htT : (t:ℝ) ≤ T) :
    ∫ f, boxMax t (velocity ρ frames (marks ∘ flags) 0) ⌊(t:ℝ)⌋₊ 0 f ^ pe ∂ρ ≤
      Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T t ^ pe := by
  have h := moment_le_of_pnorm_le (pnorm_le_Mr hcρ hα h1 htT).1
  rw [Real.toNNReal_coe] at h
  refine le_trans (le_of_eq ?_) h
  refine integral_congr_ae ?_
  filter_upwards [film_ready hcρ] with f hf
  rw [← Xr_box hf, abs_of_nonneg (Xr_nonneg _ _ _)]

/-- (3) The size of a piece: E(W_i / M_r)^80 ≤ 9 m · m^{−5} for r = m t, n ≤ 4 m t,
1 ≤ t ≤ T. -/
theorem Wp_size (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {T : ℝ} {t : Time}
    (h1 : 1 ≤ (t:ℝ)) (htT : (t:ℝ) ≤ T) {m n : ℕ} (hm : 1 ≤ m)
    (hn : (n:ℝ) ≤ 4 * m * t) (i : ℕ) :
    Integrable (fun f => (Wp t (velocity ρ frames (marks ∘ flags) 0) n i f /
        Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T (cut t m)) ^ pe) ρ ∧
      ∫ f, (Wp t (velocity ρ frames (marks ∘ flags) 0) n i f /
        Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T (cut t m)) ^ pe ∂ρ ≤
        9 * m / (m:ℝ) ^ 5 := by
  obtain ⟨V, hV⟩ : ∃ V, V = velocity ρ frames (marks ∘ flags) 0 := ⟨_, rfl⟩
  rw [← hV]
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hr : ((cut t m : Time) : ℝ) = m * t := cut_coe t m
  have hb := boxMax_moment hcρ t V n ⌊(t:ℝ)⌋₊ (p := pe) (by rw [hV]; exact boxX_int hcρ hα t)
  have hX : ∫ f, boxMax t V ⌊(t:ℝ)⌋₊ 0 f ^ pe ∂ρ ≤ Mr ρ frames flags V T t ^ pe := by
    rw [hV]; exact boxX_moment hcρ hα h1 htT
  have hcount : (nbox n ⌊(t:ℝ)⌋₊ : ℝ) ≤ 9 * m :=
    nbox_le h1 hm1 (Nat.sub_one_lt_floor _) hn
  have hlaw : ∫ f, Wp t V n i f ^ pe ∂ρ = ∫ f, boxMax t V n 0 f ^ pe ∂ρ :=
    Wp_integral hcρ t V n i (Φ := fun x => x ^ pe) (measurable_id.pow_const pe)
  have hWi : Integrable (fun f => Wp t V n i f ^ pe) ρ := Wp_int hcρ t V n i hb.1
  have hMt : 0 < Mr ρ frames flags V T t := by rw [hV]; exact Mr_pos' T (by linarith)
  have hMr : Mr ρ frames flags V T (cut t m) ^ pe = (m:ℝ) ^ 5 * Mr ρ frames flags V T t ^ pe := by
    rw [hV, Mr_pow T (by positivity), Mr_pow T (by positivity), hr, mul_pow]; ring
  have hMtp : 0 < Mr ρ frames flags V T t ^ pe := pow_pos hMt _
  have hm5 : (0:ℝ) < (m:ℝ) ^ 5 := by positivity
  have e : (fun f => (Wp t V n i f / Mr ρ frames flags V T (cut t m)) ^ pe) =
      fun f => Wp t V n i f ^ pe / Mr ρ frames flags V T (cut t m) ^ pe := by
    funext f; rw [div_pow]
  rw [e]
  refine ⟨hWi.div_const _, ?_⟩
  rw [integral_div, hlaw, hMr, div_le_div_iff₀ (by positivity) hm5]
  have hm0 : (0:ℝ) ≤ 9 * m := by positivity
  calc (∫ f, boxMax t V n 0 f ^ pe ∂ρ) * (m:ℝ) ^ 5
      ≤ (nbox n ⌊(t:ℝ)⌋₊ * ∫ f, boxMax t V ⌊(t:ℝ)⌋₊ 0 f ^ pe ∂ρ) * (m:ℝ) ^ 5 := by
        gcongr; exact hb.2
    _ ≤ (9 * m * Mr ρ frames flags V T t ^ pe) * (m:ℝ) ^ 5 := by
        gcongr
        · exact integral_nonneg fun f => pow_nonneg (boxMax_nonneg _ _ _ _ _) _
    _ = 9 * m * ((m:ℝ) ^ 5 * Mr ρ frames flags V T t ^ pe) := by ring

/-! ### (5) The exceptional event -/

/-- (5) E X_r^80 ≤ E(Σ W_i)^80 + E[X_r^80; B] for a measurable B containing the reach event. -/
theorem Xr_split (hcρ : MarkedClocks α ρ frames flags) (t : Time) (v : ℝ) {m n : ℕ}
    (hm : 1 ≤ m) {D : ℝ} (hD : 0 ≤ D) (hn : (⌊((cut t m : Time) : ℝ)⌋₊ : ℝ) + m * D ≤ n)
    {B : Set Film} (hB : MeasurableSet B) (hsub : reachEvent t m n D ⊆ B)
    (hint : Integrable (fun f => Xr frames flags v (cut t m) f ^ pe) ρ)
    (hS : Integrable (fun f => (∑ i ∈ range m, Wp t v n i f) ^ pe) ρ) :
    ∫ f, Xr frames flags v (cut t m) f ^ pe ∂ρ ≤
      ∫ f, (∑ i ∈ range m, Wp t v n i f) ^ pe ∂ρ +
        ∫ f, B.indicator (fun f => Xr frames flags v (cut t m) f ^ pe) f ∂ρ := by
  have hI2 := hint.indicator hB
  rw [← integral_add hS hI2]
  refine integral_mono_ae hint (hS.add hI2) ?_
  filter_upwards [film_ready hcρ] with f hf
  show _ ≤ (∑ i ∈ range m, Wp t v n i f) ^ pe +
    B.indicator (fun f => Xr frames flags v (cut t m) f ^ pe) f
  have hs0 : 0 ≤ (∑ i ∈ range m, Wp t v n i f) ^ pe :=
    pow_nonneg (sum_nonneg fun i _ => Wp_nonneg _ _ _ _ _) _
  by_cases hfB : f ∈ B
  · rw [Set.indicator_of_mem hfB]; linarith
  · rw [Set.indicator_of_notMem hfB, add_zero]
    exact pow_le_pow_left₀ (Xr_nonneg _ _ _)
      (Xr_le_pieces hf t v hm hD hn fun h => hfB (hsub h)) pe

/-- A pointwise split: E[f; B] ≤ E f² / L + L ρ(B). -/
lemma ind_le_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) {B : Set Ω} (hB : MeasurableSet B) (hf : Integrable f μ)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ) {L : ℝ} (hL : 0 < L) :
    ∫ ω, B.indicator f ω ∂μ ≤ (∫ ω, f ω ^ 2 ∂μ) / L + L * μ.real B := by
  have hind : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const (1:ℝ)).indicator hB
  have hg : Integrable (fun ω => f ω ^ 2 / L + L * B.indicator 1 ω) μ :=
    (hf2.div_const _).add (hind.const_mul _)
  have hpt : ∀ ω, B.indicator f ω ≤ f ω ^ 2 / L + L * B.indicator 1 ω := fun ω => by
    have hq : 0 ≤ f ω ^ 2 / L := by positivity
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      rcases le_total (f ω) L with h | h
      · linarith
      · have : f ω ≤ f ω ^ 2 / L := by
          rw [le_div_iff₀ hL, sq]; exact mul_le_mul_of_nonneg_left h (hf0 ω)
        linarith
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero, add_zero]
      exact hq
  refine (integral_mono (hf.indicator hB) hg hpt).trans (le_of_eq ?_)
  rw [integral_add (hf2.div_const _) (hind.const_mul _), integral_div, integral_const_mul,
    integral_indicator_one hB]

/-- Cauchy–Schwarz on an event: E[f; B] ≤ √(4 E f² ρ(B)). -/
lemma ind_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) {B : Set Ω} (hB : MeasurableSet B) (hf : Integrable f μ)
    (hf2 : Integrable (fun ω => f ω ^ 2) μ) :
    ∫ ω, B.indicator f ω ∂μ ≤ Real.sqrt (4 * (∫ ω, f ω ^ 2 ∂μ) * μ.real B) := by
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ ω, B.indicator f ω ∂μ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ ω, f ω ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = μ.real B := ⟨_, rfl⟩
  rw [← hI, ← hA, ← hb]
  have hb0 : 0 ≤ b := by rw [hb]; exact measureReal_nonneg
  rcases le_or_gt I 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le hb0 with hb' | hb'
  · exfalso
    have hμ : μ B = 0 := (measureReal_eq_zero_iff).mp (by rw [← hb, ← hb'])
    have : I = 0 := by rw [hI, integral_indicator hB, setIntegral_measure_zero _ hμ]
    linarith
  have hs := ind_le_split hf0 hB hf hf2 (L := I / (2 * b)) (by positivity)
  rw [← hI, ← hA, ← hb] at hs
  have e : A / (I / (2 * b)) + I / (2 * b) * b = 2 * A * b / I + I / 2 := by
    field_simp
  rw [e] at hs
  have h2 : I ^ 2 ≤ 4 * A * b := by
    have h3 : I / 2 ≤ 2 * A * b / I := by linarith
    rw [le_div_iff₀ h] at h3
    nlinarith
  exact Real.le_sqrt_of_sq_le h2

/-- (5) The exceptional event by Cauchy–Schwarz and the 160th moment:
E[X_t^80; B] ≤ √(4 C (2t+1)(1+t)^160 ρ(B)). -/
theorem Xr_bad (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Time) {B : Set Film}, MeasurableSet B →
      ∫ f, B.indicator
          (fun f => Xr frames flags (velocity ρ frames (marks ∘ flags) 0) t f ^ pe) f ∂ρ ≤
        Real.sqrt (4 * (C * (2 * (t:ℝ) + 1) * (1 + (t:ℝ)) ^ (2 * pe)) * ρ.real B) := by
  obtain ⟨C, hC, h⟩ := Xr_high hcρ hα
  refine ⟨C, hC, fun t B hB => ?_⟩
  have e : (fun f => (Xr frames flags (velocity ρ frames (marks ∘ flags) 0) t f ^ pe) ^ 2) =
      fun f => Xr frames flags (velocity ρ frames (marks ∘ flags) 0) t f ^ (2 * pe) := by
    funext f; rw [← pow_mul, mul_comm]
  have hf2 : Integrable
      (fun f => (Xr frames flags (velocity ρ frames (marks ∘ flags) 0) t f ^ pe) ^ 2) ρ := by
    rw [e]; exact (h t).1
  refine (ind_le_sqrt (fun f => pow_nonneg (Xr_nonneg _ _ _) _) hB (Xr_int hcρ hα t) hf2).trans ?_
  rw [e]
  gcongr
  exact (h t).2

end Film

end TetrominoDeposition.Cell.Edge
