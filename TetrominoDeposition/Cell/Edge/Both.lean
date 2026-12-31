/-
Le Chen. The edge chord, module 5 (paths): the box weights, their tails and independence, and
the path bounds E:power-edge-both. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.Edge.Windows
public import TetrominoDeposition.Cell.FilmShift
public import TetrominoDeposition.Cell.FilmInverse
public import TetrominoDeposition.Cell.FilmModel
public import TetrominoDeposition.Cell.OutwardLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal Nat

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### Boxes of sites -/

/-- The box width ⌊t⌋, kept at least one so that every box is nonempty
(for t ≥ 1 it is ⌊t⌋). -/
def bw (t : Time) : ℕ := max 1 ⌊(t:ℝ)⌋₊

lemma bw_pos (t : Time) : 0 < bw t := lt_of_lt_of_le one_pos (le_max_left _ _)

lemma bw_eq {t : Time} (ht : 1 ≤ (t:ℝ)) : bw t = ⌊(t:ℝ)⌋₊ :=
  max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ht).ne')

lemma bw_le {t : Time} (ht : 1 ≤ (t:ℝ)) : (bw t : ℝ) ≤ t := by
  rw [bw_eq ht]; exact Nat.floor_le t.2

lemma le_two_bw {t : Time} (ht : 1 ≤ (t:ℝ)) : (t:ℝ) ≤ 2 * bw t := by
  rw [bw_eq ht]
  have h1 := Nat.lt_floor_add_one (t:ℝ)
  have h2 : (1:ℝ) ≤ ⌊(t:ℝ)⌋₊ := by exact_mod_cast Nat.floor_pos.mpr ht
  linarith

/-- The box of index j and width w. -/
def box (w : ℕ) (j : ℤ) : Finset ℤ := Finset.Ico (j * w) ((j + 1) * w)

lemma mem_box {w : ℕ} {j y : ℤ} : y ∈ box w j ↔ j * w ≤ y ∧ y < j * w + w := by
  simp only [box, Finset.mem_Ico]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma box_nonempty {w : ℕ} (hw : 0 < w) (j : ℤ) : (box w j).Nonempty :=
  ⟨j * w, mem_box.mpr ⟨le_rfl, by have : (0:ℤ) < w := by exact_mod_cast hw
                                  linarith⟩⟩

lemma mem_box_div {w : ℕ} (hw : 0 < w) (y : ℤ) : y ∈ box w (y / w) := by
  have hw' : (0:ℤ) < w := by exact_mod_cast hw
  have h1 := Int.mul_ediv_add_emod y w
  have h2 := Int.emod_nonneg y hw'.ne'
  have h3 := Int.emod_lt_of_pos y hw'
  refine mem_box.mpr ⟨?_, ?_⟩ <;> nlinarith

/-- Box indices move by at most the displacement over w, plus one. -/
lemma div_sub_div_le {w : ℕ} (hw : 0 < w) (a b : ℤ) :
    (w : ℤ) * |a / w - b / w| ≤ |a - b| + w := by
  have hw' : (0:ℤ) < w := by exact_mod_cast hw
  have ha := Int.mul_ediv_add_emod a w
  have hb := Int.mul_ediv_add_emod b w
  have ha0 := Int.emod_nonneg a hw'.ne'
  have hb0 := Int.emod_nonneg b hw'.ne'
  have ha1 := Int.emod_lt_of_pos a hw'
  have hb1 := Int.emod_lt_of_pos b hw'
  have e : (w : ℤ) * (a / w - b / w) = (a - b) - (a % w - b % w) := by linarith
  have hr : |a % w - b % w| ≤ w := abs_le.mpr ⟨by linarith, by linarith⟩
  calc (w : ℤ) * |a / w - b / w| = |(w : ℤ) * (a / w - b / w)| := by
        rw [abs_mul, abs_of_pos hw']
    _ = |(a - b) - (a % w - b % w)| := by rw [e]
    _ ≤ |a - b| + |a % w - b % w| := abs_sub _ _
    _ ≤ |a - b| + w := by linarith

lemma box_zero_sub_sites {t : Time} : box (bw t) 0 ⊆ sites t := by
  intro y hy
  rw [mem_box] at hy
  simp only [sites, Finset.mem_Icc]
  have h : (bw t : ℤ) ≤ (⌊(t:ℝ)⌋₊ : ℤ) + 1 := by
    have : bw t ≤ ⌊(t:ℝ)⌋₊ + 1 := max_le (by omega) (by omega)
    exact_mod_cast this
  constructor <;> linarith [hy.1, hy.2]

/-! ### Box maxima of a site weight, and their translation -/

/-- The maximum of a site weight over the box of index j. -/
def boxSup (t : Time) (F : Film → ℤ → ℝ) (j : ℤ) (G : Film) : ℝ :=
  (box (bw t) j).sup' (box_nonempty (bw_pos t) j) fun y => F G y

lemma le_boxSup (t : Time) (F : Film → ℤ → ℝ) (G : Film) (y : ℤ) :
    F G y ≤ boxSup t F (y / bw t) G :=
  Finset.le_sup' (fun y => F G y) (mem_box_div (bw_pos t) y)

lemma boxSup_meas (t : Time) {F : Film → ℤ → ℝ} (hF : ∀ y, Measurable fun G => F G y)
    (j : ℤ) : Measurable (boxSup t F j) := by
  have e : boxSup t F j = (box (bw t) j).sup' (box_nonempty (bw_pos t) j)
      (fun y G => F G y) := by
    funext G; simp only [boxSup, Finset.sup'_apply]
  rw [e]
  exact Finset.measurable_sup' _ fun y _ => hF y

/-- The box maximum of index j, translated by −j w, is the box maximum of index 0. -/
lemma boxSup_shift (t : Time) {F : Film → ℤ → ℝ} {G G' : Film} (j : ℤ)
    (hF : ∀ y, F G' (y + -(j * bw t)) = F G y) :
    boxSup t F j G = boxSup t F 0 G' := by
  set w := bw t
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun y hy => ?_
    rw [← hF y]
    refine Finset.le_sup' (fun y => F G' y) ?_
    rw [mem_box] at hy ⊢
    constructor <;> linarith [hy.1, hy.2]
  · refine Finset.sup'_le _ _ fun y hy => ?_
    have e := hF (y + j * w)
    rw [show y + j * w + -(j * w) = y by ring] at e
    rw [e]
    refine Finset.le_sup' (fun y => F G y) ?_
    rw [mem_box] at hy ⊢
    constructor <;> linarith [hy.1, hy.2]

section Roll

variable {f : Film}

lemma excerpt_zero' (t : Time) (f : Film) : excerpt 0 t f = early t f := by
  simp [excerpt, late_zero]

lemma pathTop_roll (hf : readyFilm f) (a s : Time) (k y : ℤ) :
    pathTop s (roll k (excerpt a s f)) (y + k) = pathTop s (excerpt a s f) y := by
  classical
  unfold pathTop
  rw [← (Equiv.addRight k).iSup_comp]
  congr 1
  funext x
  simp only [Equiv.coe_addRight]
  congr 1
  funext q
  exact if_congr (shift_probe hf a s k x y q) rfl rfl

lemma reachTop_roll (hf : readyFilm f) (a s : Time) (k y : ℤ) :
    reachTop s (roll k (excerpt a s f)) (y + k) = reachTop s (excerpt a s f) y := by
  classical
  unfold reachTop
  have h : ∀ (m : ℕ) (q : ℤ), probe (initialWindow s) (y + k + m) (y + k) q
      (tape (roll k (excerpt a s f))) ↔ probe (initialWindow s) (y + m) y q
      (tape (excerpt a s f)) := fun m q => by
    rw [show y + k + (m:ℤ) = (y + m) + k by ring]; exact shift_probe hf a s k _ _ _
  congr 1
  funext m
  exact if_congr (exists_congr fun q => h m q) rfl rfl

lemma pathTop_roll_early (hf : readyFilm f) (t : Time) (k y : ℤ) :
    pathTop t (early t (roll k f)) (y + k) = pathTop t (early t f) y := by
  rw [← roll_early, ← excerpt_zero']; exact pathTop_roll hf 0 t k y

lemma reachTop_roll_early (hf : readyFilm f) (t : Time) (k y : ℤ) :
    reachTop t (early t (roll k f)) (y + k) = reachTop t (early t f) y := by
  rw [← roll_early, ← excerpt_zero']; exact reachTop_roll hf 0 t k y

end Roll

/-! ### The box weights and the time-reversed rows -/

/-- The b-weight of box j: the positive part of the best path weight in the box above t v0,
in units of M. -/
def Hb (t : Time) (v0 M : ℝ) (j : ℤ) (G : Film) : ℝ :=
  max (boxSup t (pathTop t) j G - t * v0) 0 / M

/-- The z-weight of box j: the positive part of the largest reach into the box beyond a t,
in units of a t. -/
def Hz (t : Time) (a : ℝ) (j : ℤ) (G : Film) : ℝ :=
  max (boxSup t (reachTop t) j G - a * t) 0 / (a * t)

lemma Hb_meas (t : Time) (v0 M : ℝ) (j : ℤ) : Measurable (Hb t v0 M j) :=
  (((boxSup_meas t (fun y => pathTop_meas t y) j).sub_const _).max measurable_const).div_const _

lemma Hz_meas (t : Time) (a : ℝ) (j : ℤ) : Measurable (Hz t a j) :=
  (((boxSup_meas t (fun y => reachTop_meas t y) j).sub_const _).max measurable_const).div_const _

lemma Hb_nonneg (t : Time) (v0 : ℝ) {M : ℝ} (hM : 0 ≤ M) (j : ℤ) (G : Film) :
    0 ≤ Hb t v0 M j G := div_nonneg (le_max_right _ _) hM

lemma Hz_nonneg (t : Time) {a : ℝ} (ha : 0 ≤ a) (j : ℤ) (G : Film) : 0 ≤ Hz t a j G :=
  div_nonneg (le_max_right _ _) (mul_nonneg ha t.2)

section Rows

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval} {g : Ω → Film}

/-- The b-rows, time reversed: row i is the window k − 1 − i counted from time zero. -/
def Zb (g : Ω → Film) (t : Time) (v0 M : ℝ) (k i : ℕ) (j : ℤ) (ω : Ω) : ℝ :=
  Hb t v0 M j (excerpt (cut t (rev k i)) t (g ω))

/-- The z-rows, time reversed. -/
def Zz (g : Ω → Film) (t : Time) (a : ℝ) (k i : ℕ) (j : ℤ) (ω : Ω) : ℝ :=
  Hz t a j (excerpt (cut t (rev k i)) t (g ω))

lemma Zb_meas (hg : Measurable g) (t : Time) (v0 M : ℝ) (k i : ℕ) (j : ℤ) :
    Measurable (Zb g t v0 M k i j) :=
  (Hb_meas t v0 M j).comp ((excerpt_meas _ _).comp hg)

lemma Zz_meas (hg : Measurable g) (t : Time) (a : ℝ) (k i : ℕ) (j : ℤ) :
    Measurable (Zz g t a k i j) :=
  (Hz_meas t a j).comp ((excerpt_meas _ _).comp hg)

/-- The b-rows are independent. -/
theorem Zb_indep (hcρ : MarkedClocks α ρ frames flags) (hg : MeasurePreserving g P ρ)
    (t : Time) (v0 M : ℝ) (k : ℕ) : iIndepFun (row (Zb g t v0 M k)) P := by
  have hm : Measurable fun (G : Film) (j : ℤ) => Hb t v0 M j G :=
    Measurable.of_eval fun j => Hb_meas t v0 M j
  have h1 := ((excerpts_indep hcρ t).precomp (rev_injective k)).comp
    (fun _ (G : Film) (j : ℤ) => Hb t v0 M j G) (fun _ => hm)
  exact iIndepFun_pullback hg (fun i => hm.comp (excerpt_meas _ _)) h1

/-- The z-rows are independent. -/
theorem Zz_indep (hcρ : MarkedClocks α ρ frames flags) (hg : MeasurePreserving g P ρ)
    (t : Time) (a : ℝ) (k : ℕ) : iIndepFun (row (Zz g t a k)) P := by
  have hm : Measurable fun (G : Film) (j : ℤ) => Hz t a j G :=
    Measurable.of_eval fun j => Hz_meas t a j
  have h1 := ((excerpts_indep hcρ t).precomp (rev_injective k)).comp
    (fun _ (G : Film) (j : ℤ) => Hz t a j G) (fun _ => hm)
  exact iIndepFun_pullback hg (fun i => hm.comp (excerpt_meas _ _)) h1

/-- Every window has the law of the first. -/
lemma row_law (hcρ : MarkedClocks α ρ frames flags) (hg : MeasurePreserving g P ρ)
    {H : Film → ℝ} (hH : Measurable H) (t : Time) (m : ℕ) (x : ℝ) :
    P {ω | x < H (excerpt (cut t m) t (g ω))} = ρ {f | x < H (early t f)} := by
  have hS : MeasurableSet {r : ℝ | x < r} := measurableSet_Ioi
  have e : {ω | x < H (excerpt (cut t m) t (g ω))} =
      g ⁻¹' (excerpt (cut t m) t ⁻¹' (H ⁻¹' {r | x < r})) := rfl
  rw [e, hg.measure_preimage ((excerpt_meas _ _) (hH hS)).nullMeasurableSet,
    ← Measure.map_apply (excerpt_meas _ _) (hH hS), excerpt_law hcρ, pastLaw,
    Measure.map_apply (early_meas t) (hH hS)]
  rfl

/-- Every box has the law of the box at zero. -/
lemma box_law (hcρ : MarkedClocks α ρ frames flags) (t : Time) {F : Film → ℤ → ℝ}
    (hF : ∀ y, Measurable fun G => F G y)
    (hroll : ∀ f, readyFilm f → ∀ k y, F (early t (roll k f)) (y + k) = F (early t f) y)
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (j : ℤ) (x : ℝ) :
    ρ {f | x < Φ (boxSup t F j (early t f))} = ρ {f | x < Φ (boxSup t F 0 (early t f))} := by
  set k := -(j * bw t)
  have hae : ∀ᵐ f ∂ρ, boxSup t F j (early t f) = boxSup t F 0 (early t (roll k f)) :=
    (film_ready hcρ).mono fun f hf => boxSup_shift t j (fun y => hroll f hf k y)
  have hS : MeasurableSet {f | x < Φ (boxSup t F 0 (early t f))} :=
    measurableSet_lt measurable_const (hΦ.comp ((boxSup_meas t hF 0).comp (early_meas t)))
  calc ρ {f | x < Φ (boxSup t F j (early t f))}
      = ρ {f | x < Φ (boxSup t F 0 (early t (roll k f)))} :=
        measure_congr (hae.mono fun f hf => by simp only [Set.mem_ofPred_eq, hf])
    _ = ρ (roll k ⁻¹' {f | x < Φ (boxSup t F 0 (early t f))}) := rfl
    _ = _ := (roll_mp hcρ k).measure_preimage hS.nullMeasurableSet

lemma Zb_law (hcρ : MarkedClocks α ρ frames flags) (hg : MeasurePreserving g P ρ)
    (t : Time) (v0 M : ℝ) (k i : ℕ) (j : ℤ) (x : ℝ) :
    P {ω | x < Zb g t v0 M k i j ω} = P {ω | x < Hb t v0 M 0 (early t (g ω))} := by
  have hΦ : Measurable fun r : ℝ => max (r - t * v0) 0 / M := by fun_prop
  rw [show {ω | x < Zb g t v0 M k i j ω} =
      {ω | x < Hb t v0 M j (excerpt (cut t (rev k i)) t (g ω))} from rfl,
    row_law hcρ hg (Hb_meas t v0 M j)]
  have h := box_law hcρ t (fun y => pathTop_meas t y)
    (fun f hf k y => pathTop_roll_early hf t k y) hΦ j x
  simp only [Hb] at h ⊢
  rw [h]
  have hS : MeasurableSet {f | x < Hb t v0 M 0 (early t f)} :=
    measurableSet_lt measurable_const ((Hb_meas t v0 M 0).comp (early_meas t))
  exact (hg.measure_preimage hS.nullMeasurableSet).symm

lemma Zz_law (hcρ : MarkedClocks α ρ frames flags) (hg : MeasurePreserving g P ρ)
    (t : Time) (a : ℝ) (k i : ℕ) (j : ℤ) (x : ℝ) :
    P {ω | x < Zz g t a k i j ω} = ρ {f | x < Hz t a 0 (early t f)} := by
  have hΦ : Measurable fun r : ℝ => max (r - a * t) 0 / (a * t) := by fun_prop
  rw [show {ω | x < Zz g t a k i j ω} =
      {ω | x < Hz t a j (excerpt (cut t (rev k i)) t (g ω))} from rfl,
    row_law hcρ hg (Hz_meas t a j)]
  have h := box_law hcρ t (fun y => reachTop_meas t y)
    (fun f hf k y => reachTop_roll_early hf t k y) hΦ j x
  simp only [Hz] at h ⊢
  exact h

end Rows

/-! ### Tails of the box weights -/

section Tails

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}

omit [IsProbabilityMeasure P] in
lemma aemeasurable_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {F : ι → Ω → ℝ}
    (hF : ∀ i ∈ s, AEMeasurable (F i) P) : AEMeasurable (fun ω => s.sup' hs fun i => F i ω) P := by
  have e : (fun ω => s.sup' hs fun i => F i ω) = s.sup' hs F := by
    funext ω; simp only [Finset.sup'_apply]
  rw [e]
  exact Finset.sup'_induction hs F (p := fun G => AEMeasurable G P)
    (fun _ h₁ _ h₂ => h₁.sup h₂) hF

lemma Xr_aemeas (hc : MarkedClocks α P N B) (v : ℝ) (t : Time) :
    AEMeasurable (Xr N B v t) P :=
  aemeasurable_sup' _ fun y _ =>
    ((lineScore_ae (cell_inputs hc) y (initialWindow t) .output 0).sub_const _).max
      aemeasurable_const

/-- The p-th power of X_t is integrable. -/
lemma Xr_integrable (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (t : Time) :
    Integrable (fun ω => |Xr N B (velocity P N (marks ∘ B) 0) t ω| ^ pe) P := by
  set V := velocity P N (marks ∘ B) 0
  obtain ⟨-, -, hm⟩ := flat_moment hc hα
  obtain ⟨Cb, hCb⟩ := hm t
  choose G hGi _hGb hGd using hCb t le_rfl
  have hG0 : ∀ y ω, 0 ≤ G y ω := fun y ω => (pow_nonneg (abs_nonneg _) _).trans (hGd y ω)
  have hint : Integrable (fun ω => ∑ y ∈ sites t, G y ω) P :=
    integrable_finsetSum _ fun y _ => hGi y
  refine hint.mono' ((continuous_abs.measurable.comp_aemeasurable
    (Xr_aemeas hc V t)).pow_const pe).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' ⟨0, zero_mem_sites t⟩
    (fun y => max (flat N B t y ω - t * V) 0)
  have hx : |Xr N B V t ω| ≤ |flat N B t y ω - t * V| := by
    rw [abs_of_nonneg (Xr_nonneg V t ω)]
    simp only [Xr, he]
    exact max_le (le_abs_self _) (abs_nonneg _)
  calc |Xr N B V t ω| ^ pe ≤ |flat N B t y ω - t * V| ^ pe := by gcongr
    _ ≤ G y ω := hGd y ω
    _ ≤ _ := Finset.single_le_sum (fun y _ => hG0 y ω) hy

omit [IsProbabilityMeasure P] in
lemma Mr_pos {v T t : ℝ} (ht : 0 < t) : 0 < Mr P N B v T t :=
  mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (Real.rpow_pos_of_pos ht _)

/-- The tail of the b-weights: P(x < Z) ≤ (1/x)^80 for 1 ≤ t ≤ T. -/
theorem Zb_tail (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    (hcρ : MarkedClocks α ρ frames flags) (hg : MeasurePreserving g P ρ)
    (htape : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω))) {t : Time} {T : ℝ}
    (h1 : 1 ≤ (t:ℝ)) (htT : (t:ℝ) ≤ T) (k i : ℕ) (j : ℤ) {x : ℝ} (hx : 0 < x) :
    P {ω | x < Zb g t (velocity P N (marks ∘ B) 0)
      (Mr P N B (velocity P N (marks ∘ B) 0) T t) k i j ω} ≤
      ENNReal.ofReal ((1 / x) ^ (2 * 40)) := by
  set v := velocity P N (marks ∘ B) 0
  set M := Mr P N B v T t
  have hM : 0 < M := Mr_pos (by linarith)
  rw [Zb_law hcρ hg]
  have hready : ∀ᵐ ω ∂P, readyFilm (g ω) := hg.quasiMeasurePreserving.ae (film_ready hcρ)
  set X := Xr N B v t
  have hle : ∀ᵐ ω ∂P, M * Hb t v M 0 (early t (g ω)) ≤ X ω := by
    filter_upwards [hready, htape] with ω hr ht
    have hfr : frames (g ω) = N ω := congrArg Prod.fst ht
    have hv2 : (g ω).val.2 = marks (B ω) := congrArg Prod.snd ht
    have e : M * Hb t v M 0 (early t (g ω)) =
        max (boxSup t (pathTop t) 0 (early t (g ω)) - t * v) 0 := by
      unfold Hb; field_simp
    rw [e]
    refine max_le ?_ (Xr_nonneg _ _ _)
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun y hy => ?_
    rw [pathTop_early hr, hfr, hv2]
    have h2 := Finset.le_sup' (fun y => max (flat N B t y ω - t * v) 0) (box_zero_sub_sites hy)
    have h3 : flat N B t y ω - t * v ≤ X ω := (le_max_left _ _).trans h2
    have e2 : lineScore (N ω) (marks (B ω)) y (initialWindow t) .output 0 = flat N B t y ω := rfl
    rw [e2]; linarith
  have hint := Xr_integrable hc hα t
  have hmom : ∫ ω, |X ω| ^ pe ∂P ≤ M ^ pe := by
    have h := (pnorm_le_Mr hc hα h1 htT).1
    rw [Real.toNNReal_coe] at h
    exact moment_le_of_pnorm_le h
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => by positivity) hint
    ((x * M) ^ pe)
  have hsub : {ω | x < Hb t v M 0 (early t (g ω))} ≤ᵐ[P] {ω | (x * M) ^ pe ≤ |X ω| ^ pe} := by
    filter_upwards [hle] with ω hω hs
    have hs' : x < Hb t v M 0 (early t (g ω)) := hs
    show (x * M) ^ pe ≤ |X ω| ^ pe
    have : x * M ≤ |X ω| := by
      calc x * M ≤ M * Hb t v M 0 (early t (g ω)) := by nlinarith
        _ ≤ X ω := hω
        _ ≤ |X ω| := le_abs_self _
    exact pow_le_pow_left₀ (by positivity) this pe
  have hxM : 0 < (x * M) ^ pe := by positivity
  have hreal : P.real {ω | (x * M) ^ pe ≤ |X ω| ^ pe} ≤ (1 / x) ^ (2 * 40) := by
    have h := hmk.trans hmom
    rw [← le_div_iff₀' hxM] at h
    refine h.trans (le_of_eq ?_)
    rw [mul_pow, show (2 * 40 : ℕ) = pe from rfl, div_pow, one_pow]
    field_simp
  refine (measure_mono_ae hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hreal

end Tails

/-! ### The z-weights: Poisson reach over a box -/

/-- The scale of the z-weights: b_z = (e · 80! · t)^{1/80} / √(a t), which tends to zero. -/
def bz (a : ℝ) (t : Time) : ℝ :=
  (Real.exp 1 * (80 ! : ℝ) * t) ^ (((80:ℕ):ℝ)⁻¹) / Real.sqrt (a * t)

lemma bz_pos {a : ℝ} (ha : 0 < a) {t : Time} (ht : 0 < (t:ℝ)) : 0 < bz a t := by
  unfold bz
  have : (0:ℝ) < (80 ! : ℝ) := by exact_mod_cast Nat.factorial_pos 80
  have h1 : 0 < Real.exp 1 * (80 ! : ℝ) * t := by positivity
  exact div_pos (Real.rpow_pos_of_pos h1 _) (Real.sqrt_pos.mpr (mul_pos ha ht))

lemma bz_pow {a : ℝ} (ha : 0 < a) {t : Time} (ht : 0 < (t:ℝ)) :
    bz a t ^ (2 * 40) = Real.exp 1 * (80 ! : ℝ) * t / (a * t) ^ 40 := by
  unfold bz
  have : (0:ℝ) < (80 ! : ℝ) := by exact_mod_cast Nat.factorial_pos 80
  have h1 : 0 ≤ Real.exp 1 * (80 ! : ℝ) * t := by positivity
  rw [div_pow, show 2 * 40 = 80 from rfl, Real.rpow_inv_natCast_pow h1 (by norm_num),
    show (80:ℕ) = 2 * 40 from rfl, pow_mul, Real.sq_sqrt (by positivity)]

/-- b_z is eventually below any positive level. -/
lemma bz_small {a : ℝ} (ha : 0 < a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ : ℝ, ∀ t : Time, t₀ ≤ t → bz a t ≤ δ := by
  set c := Real.exp 1 * (80 ! : ℝ)
  have hc : 0 < c := by
    have : (0:ℝ) < (80 ! : ℝ) := by exact_mod_cast Nat.factorial_pos 80
    positivity
  refine ⟨max 1 (c / (δ ^ (2 * 40) * a ^ 40)), fun t ht => ?_⟩
  have h1 : 1 ≤ (t:ℝ) := (le_max_left _ _).trans ht
  have h2 : c / (δ ^ (2 * 40) * a ^ 40) ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have hpow : bz a t ^ (2 * 40) ≤ δ ^ (2 * 40) := by
    rw [bz_pow ha ht0, div_le_iff₀ (by positivity)]
    have ht2 : (t:ℝ) ^ 2 ≤ (t:ℝ) ^ 40 := pow_le_pow_right₀ h1 (by norm_num)
    have hc' : c ≤ δ ^ (2 * 40) * a ^ 40 * t := by
      rw [div_le_iff₀ (by positivity)] at h2; linarith
    calc c * t ≤ δ ^ (2 * 40) * a ^ 40 * t * t := by nlinarith
      _ = δ ^ (2 * 40) * (a ^ 40 * t ^ 2) := by ring
      _ ≤ δ ^ (2 * 40) * (a ^ 40 * t ^ 40) := by gcongr
      _ = δ ^ (2 * 40) * (a * t) ^ 40 := by ring
  exact (pow_le_pow_iff_left₀ (bz_pos ha ht0).le hδ.le (by norm_num)).mp hpow

lemma bz_tendsto {a : ℝ} (ha : 0 < a) : Tendsto (fun t : Time => bz a t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨t₀, ht₀⟩ := bz_small ha (half_pos hδ)
  refine ⟨max 1 t₀.toNNReal, fun t ht => ?_⟩
  have h1 : (1:ℝ) ≤ t := by exact_mod_cast (le_max_left _ _).trans ht
  have h2 : t₀ ≤ t := (Real.le_coe_toNNReal t₀).trans (by exact_mod_cast (le_max_right _ _).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_pos (bz_pos ha (by linarith))]
  linarith [ht₀ t h2]

section ZTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ] {g : Ω → Film}

/-- exp(−y) ≤ 80!/y^80. -/
lemma exp_neg_le {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ (80 ! : ℝ) / y ^ 80 := by
  have h := Real.pow_div_factorial_le_exp y hy.le 80
  have hf : (0:ℝ) < (80 ! : ℝ) := by exact_mod_cast Nat.factorial_pos 80
  rw [div_le_iff₀ hf] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

/-- The tail of the z-weights: P(x < Z) ≤ (b_z/x)^80 for t ≥ 1 and α t ≥ 1. -/
theorem Zz_tail (hcρ : MarkedClocks α ρ frames flags) (hg : MeasurePreserving g P ρ)
    {t : Time} (h1 : 1 ≤ (t:ℝ)) (hat : 1 ≤ (α:ℝ) * t) (k i : ℕ) (j : ℤ) {x : ℝ} (hx : 0 < x) :
    P {ω | x < Zz g t (α:ℝ) k i j ω} ≤ ENNReal.ofReal ((bz (α:ℝ) t / x) ^ (2 * 40)) := by
  rw [Zz_law hcρ hg]
  set a : ℝ := (α : ℝ)
  have ht0 : 0 < (t:ℝ) := by linarith
  have ha : 0 < a := by
    by_contra hn; have := not_lt.mp hn; nlinarith
  set r : ℝ≥0 := fraction α * (t - 0)
  have hr : (r : ℝ) = a * t := by
    show ((fraction α * (t - 0) : ℝ≥0) : ℝ) = (α : ℝ) * t
    rw [tsub_zero, NNReal.coe_mul]; rfl
  set U : ℤ → Set Film := fun y =>
    {f | (r : ℝ) + x * (a * t) ≤ (outward true (frames f) (flags f) 0 t y : ℝ)}
  have hsub : {f | x < Hz t a 0 (early t f)} ≤ᵐ[ρ] ⋃ y ∈ box (bw t) 0, U y := by
    filter_upwards [film_ready hcρ] with f hf hs
    have hs' : x < Hz t a 0 (early t f) := hs
    show f ∈ ⋃ y ∈ box (bw t) 0, U y
    have hat0 : 0 < a * t := mul_pos ha ht0
    unfold Hz at hs'
    rw [lt_div_iff₀ hat0] at hs'
    have hpos : 0 < x * (a * t) := mul_pos hx hat0
    have hmax : x * (a * t) < boxSup t (reachTop t) 0 (early t f) - a * t := by
      rcases le_total (boxSup t (reachTop t) 0 (early t f) - a * t) 0 with h | h
      · rw [max_eq_right h] at hs'; linarith
      · rw [max_eq_left h] at hs'; exact hs'
    obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' (box_nonempty (bw_pos t) 0)
      (fun y => reachTop t (early t f) y)
    have hreach := reachTop_le hf 0 t y
    rw [excerpt_zero', zero_add] at hreach
    simp only [Set.mem_iUnion]
    refine ⟨y, hy, ?_⟩
    show (r : ℝ) + x * (a * t) ≤ (outward true (frames f) (flags f) 0 t y : ℝ)
    have hb : boxSup t (reachTop t) 0 (early t f) = reachTop t (early t f) y := he
    rw [hr]; linarith
  have hU : ∀ y, ρ.real (U y) ≤ Real.exp 1 * Real.exp (-(x * (a * t)) / Real.sqrt r) := fun y =>
    poisson_tail (outward_law hcρ (zero_le (a := t)) y true) (by rw [hr]; exact hat) _
  have hreal : ρ.real (⋃ y ∈ box (bw t) 0, U y) ≤ (bz a t / x) ^ (2 * 40) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun y _ => hU y).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((box (bw t) 0).card : ℝ) ≤ t := by
      simp only [box, zero_mul, zero_add, one_mul, Int.card_Ico, sub_zero, Int.toNat_natCast]
      exact bw_le h1
    set s := Real.sqrt (a * t)
    have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos ha ht0)
    have hs2 : s ^ 2 = a * t := Real.sq_sqrt (by positivity)
    have he : -(x * (a * t)) / Real.sqrt r = -(x * s) := by
      rw [hr, ← hs2, Real.sqrt_sq hs.le]; field_simp
    rw [he]
    have hexp := exp_neg_le (mul_pos hx hs)
    have hf : (0:ℝ) < (80 ! : ℝ) := by exact_mod_cast Nat.factorial_pos 80
    rw [div_pow, bz_pow ha ht0]
    have hxs : (x * s) ^ 80 = x ^ (2 * 40) * (a * t) ^ 40 := by
      rw [← hs2, mul_pow, ← pow_mul]
    calc ((box (bw t) 0).card : ℝ) * (Real.exp 1 * Real.exp (-(x * s)))
        ≤ t * (Real.exp 1 * ((80 ! : ℝ) / (x * s) ^ 80)) := by gcongr
      _ = Real.exp 1 * (80 ! : ℝ) * t / (a * t) ^ 40 / x ^ (2 * 40) := by
        rw [hxs]; field_simp
  refine (measure_mono_ae hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top ρ _)]
  exact ENNReal.ofReal_le_ofReal hreal

end ZTail

/-! ### The depth event -/

section Depth

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- The depth of the one-cell search over k windows, from the output 0. -/
def depthK (N : Ω → Counts) (t : Time) (k : ℕ) (ω : Ω) : ℕ :=
  extent (seek .output (N ω) {0} {-1, 0, 1} 0 (cut t k) 0)

lemma depth_bound (hc : MarkedClocks α P N B) (t : Time) (k : ℕ) :
    P.real {ω | 10 * k * (t:ℝ) < depthK N t k ω} ≤
      Real.exp ((3 * Real.exp 1 - 10) * (k * t)) := by
  have hDL := (twoSearches.2 Ω P N (cell_inputs hc).1).1 .output {0} {-1, 0, 1} 0 (cut t k)
    (zero_le (a := cut t k)) 0
  obtain ⟨-, hD⟩ := hDL
  dsimp only at hD
  obtain ⟨-, -, -, hθ⟩ := hD
  obtain ⟨hi, hb⟩ := hθ 1
  have hcard : (({-1, 0, 1} : Finset ℤ).card) = 3 := by decide
  have hcut : ((cut t k : Time) : ℝ) = k * t := by simp [cut]
  simp only [Finset.card_singleton, hcard, hcut, NNReal.coe_zero, sub_zero, one_mul,
    Nat.cast_one, Nat.cast_ofNat] at hb hi
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => (Real.exp_pos _).le) hi
    (Real.exp (10 * (k * t)))
  have hsub : {ω | 10 * k * (t:ℝ) < depthK N t k ω} ⊆
      {ω | Real.exp (10 * (k * t)) ≤ Real.exp ((extent (seek .output (N ω) {0} {-1, 0, 1} 0
        (cut t k) 0) : ℕ) : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, depthK] at hω ⊢
    exact Real.exp_le_exp.mpr (by linarith)
  have h := hmk.trans hb
  rw [← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub] at h
  refine (measureReal_mono hsub).trans (h.trans (le_of_eq ?_))
  congr 1; ring

/-- The depth over k windows exceeds 10 k t with probability tending to zero. -/
theorem depth_tendsto (hc : MarkedClocks α P N B) {t : Time} (ht : 0 < t) :
    Tendsto (fun k : ℕ => P.real {ω | 10 * k * (t:ℝ) < depthK N t k ω}) atTop (𝓝 0) := by
  have he : 3 * Real.exp 1 - 10 < 0 := by linarith [Real.exp_one_lt_d9]
  have ht' : (0:ℝ) < t := ht
  have hlim : Tendsto (fun k : ℕ => Real.exp ((3 * Real.exp 1 - 10) * (k * t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((3 * Real.exp 1 - 10) * t) * (k:ℝ)) atTop atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by nlinarith)
    refine (Real.tendsto_exp_atBot.comp h1).congr fun k => ?_
    simp only [Function.comp]; congr 1; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => measureReal_nonneg) (fun k => depth_bound hc t k)

end Depth

/-! ### Markov for the list maxima -/

section Markov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma measurable_sup'_fun {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {F : ι → Ω → ℝ}
    (hF : ∀ i ∈ s, Measurable (F i)) : Measurable (fun ω => s.sup' hs fun i => F i ω) := by
  have e : (fun ω => s.sup' hs fun i => F i ω) = s.sup' hs F := by
    funext ω; simp only [Finset.sup'_apply]
  rw [e]
  exact Finset.measurable_sup' hs hF

omit [IsProbabilityMeasure P] in
lemma maxSum_meas {Z : ℕ → ℤ → Ω → ℝ} (hmeas : ∀ i j, Measurable (Z i j)) (k V : ℕ) :
    Measurable (maxSum Z k V) :=
  measurable_sup'_fun _ fun _ _ => Finset.measurable_sum _ fun _ _ => hmeas _ _

/-- Markov's inequality on E:power-edge-lists. -/
theorem maxSum_markov {Z : ℕ → ℤ → Ω → ℝ} (hind : iIndepFun (row Z) P)
    (hmeas : ∀ i j, Measurable (Z i j)) (hZ0 : ∀ i j ω, 0 ≤ Z i j ω) {q : ℕ} (hq : 2 ≤ q)
    {b : ℝ} (hb : 0 < b)
    (htail : ∀ x : ℝ, 0 < x → ∀ i j, P {ω | x < Z i j ω} ≤ ENNReal.ofReal ((b / x) ^ (2 * q)))
    {k V c : ℕ} (hV : V ≤ c * k) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a < maxSum Z k V ω} ≤ (1 + 12 * listConst c) * b * k / a := by
  have hl := lists_max hind hmeas hZ0 hq hb htail hV
  have hm := meas_ge_le_lintegral_div
    ((maxSum_meas hmeas k V).ennreal_ofReal.aemeasurable (μ := P))
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top
  have hsub : {ω | a < maxSum Z k V ω} ⊆
      {ω | ENNReal.ofReal a ≤ ENNReal.ofReal (maxSum Z k V ω)} := fun ω hω =>
    ENNReal.ofReal_le_ofReal (le_of_lt hω)
  have hC : 0 ≤ (1 + 12 * listConst c) * b * k := by
    have := listConst_nonneg c; positivity
  refine ENNReal.toReal_le_of_le_ofReal (div_nonneg hC ha.le) ?_
  calc P {ω | a < maxSum Z k V ω} ≤ _ := measure_mono hsub
    _ ≤ _ := hm
    _ ≤ ENNReal.ofReal ((1 + 12 * listConst c) * b * k) / ENNReal.ofReal a := by gcongr
    _ = _ := (ENNReal.ofReal_div_of_pos ha).symm

end Markov

/-! ### The pathwise event E:power-edge-both -/

/-- The normalized window reward b_j = (q_j − t v0)/M. -/
def bs (t : Time) (v0 M : ℝ) (q : ℕ → ℤ) (j : ℕ) : ℝ := ((q j : ℝ) - t * v0) / M

/-- The normalized window displacement z_j = (p_j − p_{j+1} − a t)/(a t). -/
def zs (a : ℝ) (t : Time) (p : ℕ → ℤ) (j : ℕ) : ℝ := ((p j : ℝ) - p (j + 1) - a * t) / (a * t)

/-- E:power-edge-both for one realization: a chain of sites through the cuts j t, ending at
the output 0, with window rewards q_j, depth-bounded variation, the two list bounds and
the three conclusions of E:power-edge-both. -/
def bothEvent (n : Counts) (c : Marks) (t : Time) (v0 M a L ε C₀ : ℝ) (k : ℕ) : Prop :=
  ∃ p q : ℕ → ℤ, p k = 0 ∧
    (∀ j < k, passage n c (cut t j) (cut t (j + 1)) (p j) (p (j + 1)) = ↑(q j)) ∧
    ∑ j ∈ range k, |(p j : ℝ) - p (j + 1)| ≤ 10 * k * t ∧
    ∑ j ∈ range k, max (bs t v0 M q j) 0 ≤ C₀ * k ∧
    L * ∑ j ∈ range k, max (zs a t p j) 0 ≤ ε * k ∧
    -(2 * ε * k) ≤ ∑ j ∈ range k, bs t v0 M q j ∧
    ∑ j ∈ range k, max (-bs t v0 M q j) 0 ≤ (C₀ + 2) * k ∧
    ∑ j ∈ range k, |zs a t p j| ≤ (C₀ + 3) * k / L

lemma cut_succ' (t : Time) (j : ℕ) : cut t (j + 1) = cut t j + t := by
  simp only [cut]; push_cast; ring

/-- A finite chain splits into finite window rewards. -/
lemma chain_split {n : Counts} {b : Marks} {t : Time} {p : ℕ → ℤ} :
    ∀ (k : ℕ) (Q : ℤ), chainSum n b t p k = ↑Q →
      ∃ q : ℕ → ℤ, (∀ j < k, passage n b (cut t j) (cut t (j + 1)) (p j) (p (j + 1)) = ↑(q j)) ∧
        ∑ j ∈ range k, q j = Q
  | 0, Q, h => by
    have h0 : (Q : WithBot ℤ) = 0 := by rw [← h]; simp [chainSum]
    refine ⟨fun _ => 0, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    have : Q = 0 := by exact_mod_cast h0
    simp [this]
  | k + 1, Q, h => by
    rw [chainSum_succ] at h
    obtain ⟨Q', hQ'⟩ := WithBot.ne_bot_iff_exists.mp
      (show chainSum n b t p k ≠ ⊥ from fun e => by rw [e, WithBot.bot_add] at h; simp at h)
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
      (show passage n b (cut t k) (cut t (k + 1)) (p k) (p (k + 1)) ≠ ⊥ from fun e => by
        rw [e, WithBot.add_bot] at h; simp at h)
    rw [← hQ', ← hd] at h
    have hsum : Q' + d = Q := by exact_mod_cast h
    obtain ⟨q, hq, hs⟩ := chain_split k Q' hQ'.symm
    refine ⟨fun j => if j < k then q j else d, fun j hj => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · simp only [ite_eq_left hlt]; exact hq j hlt
      · dsimp only; rw [ite_eq_right (lt_irrefl _)]; exact hd.symm
    · rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl k),
        Finset.sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj), hs, hsum]

/-- The pathwise part of E:power-edge-both. -/
theorem path_event {f : Film} (hf : readyFilm f) {t : Time} (h1 : 1 ≤ (t:ℝ)) {k : ℕ}
    {v0 M a L ε C₀ : ℝ} (hM : 0 < M) (ha : 0 < a) (hL : 0 < L) (hε : ε ≤ 1)
    (hlong : (cut t k : ℝ) * (v0 + a * (L * M / (a * t))) - ε * M * k ≤
      lineScore (frames f) (marks (flags f)) 0 (initialWindow (cut t k)) .output
        (L * M / (a * t)))
    (hdepth : (extent (seek .output (frames f) {0} {-1, 0, 1} 0 (cut t k) 0) : ℝ) ≤ 10 * k * t)
    (hZb : maxSum (Zb id t v0 M k) k (21 * k) f ≤ C₀ * k)
    (hZz : L * maxSum (Zz id t a k) k (21 * k) f ≤ ε * k) :
    bothEvent (frames f) (marks (flags f)) t v0 M a L ε C₀ k := by
  set u := L * M / (a * t)
  set w := bw t
  have hw : 0 < w := bw_pos t
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have ht0 : 0 < (t:ℝ) := by linarith
  have hat : 0 < a * t := mul_pos ha ht0
  obtain ⟨p, Q, hpk, hch, hQ⟩ := best_chain (b := marks (flags f)) hf.1 hf.2 t k u
  obtain ⟨q, hq, hqs⟩ := chain_split k Q hch
  have hne : chainSum (frames f) (marks (flags f)) t p k ≠ ⊥ := by
    rw [hch]; exact WithBot.coe_ne_bot
  have hvar := chain_variation (b := flags f) hf.1 hf.2 t p k hne
  rw [hpk] at hvar
  have hvarZ : ((∑ j ∈ range k, |p j - p (j + 1)| : ℤ) : ℝ) ≤ 10 * k * t :=
    (by exact_mod_cast hvar : ((∑ j ∈ range k, |p j - p (j + 1)| : ℤ) : ℝ) ≤
      (extent (seek .output (frames f) {0} {-1, 0, 1} 0 (cut t k) 0) : ℝ)).trans hdepth
  have hvarR : ∑ j ∈ range k, |(p j : ℝ) - p (j + 1)| ≤ 10 * k * t := by
    refine le_of_eq_of_le ?_ hvarZ; push_cast; rfl
  have hwin : ∀ j < k, passage (frames f) f.val.2 (cut t j) (cut t j + t) (p j) (p (j + 1)) =
      ↑(q j) := fun j hj => by rw [flags_marks f, ← cut_succ']; exact hq j hj
  -- the window weights
  have hbj : ∀ j < k, max (bs t v0 M q j) 0 ≤ Hb t v0 M (p (j + 1) / w) (excerpt (cut t j) t f) := by
    intro j hj
    have hr := reward_le_pathTop hf (hwin j hj)
    have hb := le_boxSup t (pathTop t) (excerpt (cut t j) t f) (p (j + 1))
    unfold bs Hb
    refine max_le (div_le_div_of_nonneg_right ?_ hM.le) (by positivity)
    exact le_trans (by linarith) (le_max_left _ _)
  have hzj : ∀ j < k, max (zs a t p j) 0 ≤ Hz t a (p (j + 1) / w) (excerpt (cut t j) t f) := by
    intro j hj
    have hr := reach_le hf (show passage (frames f) f.val.2 (cut t j) (cut t j + t) (p j)
      (p (j + 1)) ≠ ⊥ by rw [hwin j hj]; exact WithBot.coe_ne_bot)
    have hb := le_boxSup t (reachTop t) (excerpt (cut t j) t f) (p (j + 1))
    push_cast at hr
    unfold zs Hz
    refine max_le (div_le_div_of_nonneg_right ?_ hat.le) (by positivity)
    exact le_trans (by linarith) (le_max_left _ _)
  -- the list of box indices, time reversed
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
  have hsv : sv ∈ signedBall k (21 * k) := by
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
  -- the two list sums
  have hreindex : ∀ (H : ℤ → Film → ℝ), ∑ j ∈ range k, H (p (j + 1) / w) (excerpt (cut t j) t f) =
      ∑ i ∈ range k, H (listOf sv i) (excerpt (cut t (rev k i)) t f) := by
    intro H
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [hlist i hi'.le]
    simp only [rev, ite_eq_left hi', Lst]
    rw [show k - 1 - i + 1 = k - i by omega]
  have hbsum : ∑ j ∈ range k, max (bs t v0 M q j) 0 ≤ C₀ * k := by
    calc ∑ j ∈ range k, max (bs t v0 M q j) 0
        ≤ ∑ j ∈ range k, Hb t v0 M (p (j + 1) / w) (excerpt (cut t j) t f) :=
          Finset.sum_le_sum fun j hj => hbj j (mem_range.mp hj)
      _ = ∑ i ∈ range k, Zb id t v0 M k i (listOf sv i) f := hreindex (Hb t v0 M)
      _ ≤ maxSum (Zb id t v0 M k) k (21 * k) f :=
          Finset.le_sup' (fun s => ∑ i ∈ range k, Zb id t v0 M k i (listOf s i) f) hsv
      _ ≤ C₀ * k := hZb
  have hzsum : L * ∑ j ∈ range k, max (zs a t p j) 0 ≤ ε * k := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hL.le) hZz
    calc ∑ j ∈ range k, max (zs a t p j) 0
        ≤ ∑ j ∈ range k, Hz t a (p (j + 1) / w) (excerpt (cut t j) t f) :=
          Finset.sum_le_sum fun j hj => hzj j (mem_range.mp hj)
      _ = ∑ i ∈ range k, Zz id t a k i (listOf sv i) f := hreindex (Hz t a)
      _ ≤ maxSum (Zz id t a k) k (21 * k) f :=
          Finset.le_sup' (fun s => ∑ i ∈ range k, Zz id t a k i (listOf s i) f) hsv
  -- the long path in normalized form
  have hcut : (cut t k : ℝ) = k * t := by simp [cut]
  have hqR : ∑ j ∈ range k, (q j : ℝ) = Q := by exact_mod_cast hqs
  have hbsum_eq : ∑ j ∈ range k, bs t v0 M q j = ((Q : ℝ) - k * t * v0) / M := by
    simp only [bs]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hqR, Finset.sum_const, card_range,
      nsmul_eq_mul]
    ring
  have hzsum_eq : L * ∑ j ∈ range k, zs a t p j = u * p 0 / M - L * k := by
    simp only [zs]
    rw [← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun j => (p j : ℝ)) k, Finset.sum_const, card_range, nsmul_eq_mul,
      hpk]
    simp only [u]
    field_simp
    ring
  have hu : a * t * u = L * M := by simp only [u]; field_simp
  have hlong' : -(ε * k) ≤ ∑ j ∈ range k, (bs t v0 M q j + L * zs a t p j) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbsum_eq, hzsum_eq]
    have h2 : (k:ℝ) * t * v0 + k * (L * M) - ε * M * k ≤ Q + u * p 0 := by
      calc (k:ℝ) * t * v0 + k * (L * M) - ε * M * k
          = (cut t k : ℝ) * (v0 + a * u) - ε * M * k := by rw [hcut, ← hu]; ring
        _ ≤ _ := hlong
        _ = Q + u * p 0 := hQ.symm
    have h3 : (k:ℝ) * L - ε * k ≤ ((Q : ℝ) - k * t * v0 + u * p 0) / M := by
      rw [le_div_iff₀ hM]; linarith
    have e : ((Q : ℝ) - k * t * v0) / M + (u * p 0 / M - L * k) =
        ((Q : ℝ) - k * t * v0 + u * p 0) / M - L * k := by ring
    rw [e]; linarith
  obtain ⟨pb1, pb2, pb3⟩ := path_bounds hL hε hlong' hbsum hzsum
  exact ⟨p, q, hpk, hq, hvarR, hbsum, hzsum, pb1, pb2, pb3⟩

/-! ### E:power-edge-both -/

section Both

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- The absolute constant C₀ = 16 (1 + 12 · listConst 21) of E:power-edge-both. -/
def edgeC0 : ℝ := 16 * (1 + 12 * listConst 21)

lemma edgeC0_pos : 0 < edgeC0 := by
  have := listConst_nonneg 21; unfold edgeC0; positivity

/-- E:power-edge-both. Under the edge profile v(u) = v0 + α|u|, for fixed L ≥ 1 and
0 < ε ≤ 1, for all t ≥ t₀ (uniformly in the horizon T ≥ t) and then all large k, with
probability at least 3/4 some chain through the cuts j t ending at the output 0 satisfies
the depth bound, the two list bounds and the three bounds of E:power-edge-both, with
b_j = (q_j − t v0)/M_t and z_j = (p_j − p_{j+1} − α t)/(α t). C₀ = `edgeC0` is absolute;
t₀ depends on α, L, ε only. -/
theorem edge_both (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ))
    (hedge : ∀ u, velocity P N (marks ∘ B) u = velocity P N (marks ∘ B) 0 + α * |u|)
    {L ε : ℝ} (hL : 1 ≤ L) (hε0 : 0 < ε) (hε : ε ≤ 1) :
    ∃ t₀ : ℝ, ∀ t : Time, t₀ ≤ t → ∀ T : ℝ, (t:ℝ) ≤ T → ∀ᶠ k : ℕ in atTop,
      (3 / 4 : ℝ) ≤ P.real {ω | bothEvent (N ω) (marks (B ω)) t (velocity P N (marks ∘ B) 0)
        (Mr P N B (velocity P N (marks ∘ B) 0) T t) α L ε edgeC0 k} := by
  obtain ⟨ρ, hρ, hcρ, g, hg, htape⟩ := build_model hc
  set lc := 1 + 12 * listConst 21 with hlc
  have hlc0 : 1 ≤ lc := by have := listConst_nonneg 21; linarith
  have hL0 : 0 < L := by linarith
  set δ := ε / (16 * L * lc)
  have hδ : 0 < δ := by positivity
  obtain ⟨t₁, ht₁⟩ := bz_small hα hδ
  refine ⟨max (max 1 (1 / (α:ℝ))) t₁, fun t ht T hT => ?_⟩
  rw [show edgeC0 = 16 * lc from rfl]
  have h1 : 1 ≤ (t:ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have hαt : 1 ≤ (α:ℝ) * t := by
    have h : 1 / (α:ℝ) ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    rw [div_le_iff₀ hα] at h; linarith
  have hbz : bz α t ≤ δ := ht₁ t ((le_max_right _ _).trans ht)
  have ht0 : (0:ℝ) < t := by linarith
  have htpos : (0 : Time) < t := by exact_mod_cast ht0
  set v0 := velocity P N (marks ∘ B) 0
  set M := Mr P N B v0 T t
  have hM : 0 < M := Mr_pos ht0
  set u := L * M / ((α:ℝ) * t)
  have hu0 : 0 ≤ u := by positivity
  have hvel : velocity P N (marks ∘ B) u = v0 + α * u := by rw [hedge u, abs_of_nonneg hu0]
  have hlong := long_path hc hα u htpos (c₁ := ε * M / 2) (by positivity)
  have hdep := depth_tendsto hc htpos
  have hev1 := hlong.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 16 by norm_num))
  have hev2 := hdep.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 16 by norm_num))
  filter_upwards [hev1, hev2, eventually_ge_atTop 1] with k hk1 hk2 hk
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  -- the two list events
  have hE3 : P.real {ω | 16 * lc * k < maxSum (Zb g t v0 M k) k (21 * k) ω} ≤ 1 / 16 := by
    refine (maxSum_markov (Zb_indep hcρ hg t v0 M k) (Zb_meas hg.measurable t v0 M k)
      (fun i j ω => Hb_nonneg t v0 hM.le j _) (q := 40) (by norm_num) one_pos
      (fun x hx i j => Zb_tail hc hα hcρ hg htape h1 hT k i j hx) (c := 21) le_rfl
      (by positivity)).trans (le_of_eq ?_)
    rw [div_eq_iff (by positivity)]; ring
  have hE4 : P.real {ω | ε * k / L < maxSum (Zz g t α k) k (21 * k) ω} ≤ 1 / 16 := by
    refine (maxSum_markov (Zz_indep hcρ hg t α k) (Zz_meas hg.measurable t α k)
      (fun i j ω => Hz_nonneg t hα.le j _) (q := 40) (by norm_num) (bz_pos hα ht0)
      (fun x hx i j => Zz_tail hcρ hg h1 hαt k i j hx) (c := 21) le_rfl
      (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : lc * bz α t * k ≤ lc * δ * k := by gcongr
    calc lc * bz α t * k ≤ lc * δ * k := this
      _ = 1 / 16 * (ε * k / L) := by simp only [δ]; field_simp
  -- the null set
  have hA : P.real {ω | ¬ (tape (g ω) = (N ω, marks (B ω)) ∧ good (N ω) ∧
      exactDepth (N ω))} = 0 := by
    have hae : ∀ᵐ ω ∂P, tape (g ω) = (N ω, marks (B ω)) ∧ good (N ω) ∧ exactDepth (N ω) := by
      filter_upwards [htape, search_event (cell_inputs hc).1] with ω h1 h2
      exact ⟨h1, h2⟩
    rw [measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]
  -- the inclusion
  set S := {ω | bothEvent (N ω) (marks (B ω)) t v0 M α L ε (16 * lc) k}
  set E1 := {ω | scoreFromZero N (marks ∘ B) .output u 0 (cut t k) ω <
        (cut t k : ℝ) * velocity P N (marks ∘ B) u - 2 * (ε * M / 2) * k}
  set E2 := {ω | 10 * k * (t:ℝ) < depthK N t k ω}
  set E3 := {ω | 16 * lc * k < maxSum (Zb g t v0 M k) k (21 * k) ω}
  set E4 := {ω | ε * k / L < maxSum (Zz g t α k) k (21 * k) ω}
  set E5 := {ω | ¬ (tape (g ω) = (N ω, marks (B ω)) ∧ good (N ω) ∧ exactDepth (N ω))}
  have hsub : Sᶜ ⊆ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩ := hn
    have hn1 : ¬ (scoreFromZero N (marks ∘ B) .output u 0 (cut t k) ω <
        (cut t k : ℝ) * velocity P N (marks ∘ B) u - 2 * (ε * M / 2) * k) := hn1
    replace hn1 := not_lt.mp hn1
    have hn2 : ¬ (10 * k * (t:ℝ) < depthK N t k ω) := hn2
    replace hn2 := not_lt.mp hn2
    have hn3 : ¬ (16 * lc * k < maxSum (Zb g t v0 M k) k (21 * k) ω) := hn3
    replace hn3 := not_lt.mp hn3
    have hn4 : ¬ (ε * k / L < maxSum (Zz g t α k) k (21 * k) ω) := hn4
    replace hn4 := not_lt.mp hn4
    have hn5 : ¬ ¬ (tape (g ω) = (N ω, marks (B ω)) ∧ good (N ω) ∧ exactDepth (N ω)) := hn5
    obtain ⟨htp, hgd, hed⟩ := not_not.mp hn5
    have hfr : frames (g ω) = N ω := congrArg Prod.fst htp
    have hmk : marks (flags (g ω)) = marks (B ω) :=
      (flags_marks (g ω)).symm.trans (congrArg Prod.snd htp)
    have hf : readyFilm (g ω) := ⟨by rw [hfr]; exact hgd, by rw [hfr]; exact hed⟩
    have hlong' : (cut t k : ℝ) * (v0 + α * (L * M / (α * t))) - ε * M * k ≤
        lineScore (frames (g ω)) (marks (flags (g ω))) 0 (initialWindow (cut t k)) .output
          (L * M / (α * t)) := by
      rw [hfr, hmk]
      have e : (cut t k : ℝ) * velocity P N (marks ∘ B) u - 2 * (ε * M / 2) * k =
          (cut t k : ℝ) * (v0 + α * u) - ε * M * k := by rw [hvel]; ring
      rw [e] at hn1
      exact hn1
    have hdepth : (extent (seek .output (frames (g ω)) {0} {-1, 0, 1} 0 (cut t k) 0) : ℝ) ≤
        10 * k * t := by rw [hfr]; exact hn2
    have hZz : L * maxSum (Zz id t α k) k (21 * k) (g ω) ≤ ε * k := by
      have : maxSum (Zz id t α k) k (21 * k) (g ω) ≤ ε * k / L := hn4
      rw [le_div_iff₀ hL0] at this; linarith
    have hev := path_event hf h1 hM hα hL0 hε hlong' hdepth hn3 hZz
    rw [hfr, hmk] at hev
    exact hω hev
  have hsplit : 1 ≤ P.real S + P.real Sᶜ := by
    have := measureReal_union_le (μ := P) S Sᶜ
    rwa [Set.union_compl_self, probReal_univ] at this
  have hc' := measureReal_mono (μ := P) hsub (measure_ne_top _ _)
  have u1 := measureReal_union_le (μ := P) (E1 ∪ E2 ∪ E3 ∪ E4) E5
  have u2 := measureReal_union_le (μ := P) (E1 ∪ E2 ∪ E3) E4
  have u3 := measureReal_union_le (μ := P) (E1 ∪ E2) E3
  have u4 := measureReal_union_le (μ := P) E1 E2
  linarith

end Both

end TetrominoDeposition.Cell.Edge
