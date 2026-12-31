/-
Le Chen. Joins, stage J2: one pair of sites. Book, Chapter 16 ("One pair of sites").
-/
module

public import TetrominoDeposition.Ring.Join.Follow
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace TetrominoDeposition.Ring.Join

open Graphical

/-- An event on the clocks has the same measure on Ω × coins as on Ω. Outer
measures, so the event need not be measurable (`Measure.prod_prod` holds for arbitrary sets):
no measurability step is used here. -/
lemma clock_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Set Ω) : (P.prod coins) (Prod.fst ⁻¹' E) = P E := by
  rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]

lemma clock_event_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Set Ω) : (P.prod coins).real (Prod.fst ⁻¹' E) = P.real E := by
  simp only [measureReal_def, clock_event]

/-- `follow_cond` with a weight on the past, e.g. the indicator of the good event
at the start of a stage: the stage bound is iterated on that event only. -/
lemma follow_cond_weighted {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → A} {Z : Ω → B}
    (hY : Measurable Y) (hZ : Measurable Z) (hI : IndepFun Y Z P)
    {D : A → ℝ} (hDm : Measurable D) (hD : ∀ y, 0 ≤ D y) {w : A → ℝ≥0∞} (hw : Measurable w)
    {Φ : A × B → ℝ} (hΦ : Measurable Φ) {c κ K l : ℝ} (hκ : 0 < κ)
    (hE : ∀ y, Integrable (fun z => exp (κ * |Φ (y, z)|)) (P.map Z))
    (hK : ∀ y, ∫ z, exp (κ * |Φ (y, z)|) ∂(P.map Z) ≤ K)
    (hm : ∀ y, ∫ z, Φ (y, z) ∂(P.map Z) ≤ -c / 2)
    (hl : 0 < l) (hlk : l ≤ κ / 2) (hlc : l ≤ c * κ ^ 2 / (64 * K)) :
    ∫⁻ ω, w (Y ω) * ENNReal.ofReal (exp (l * |D (Y ω) + Φ (Y ω, Z ω)|)) ∂P ≤
      ENNReal.ofReal (1 - c * l / 4) * ∫⁻ ω, w (Y ω) * ENNReal.ofReal (exp (l * D (Y ω))) ∂P +
        ENNReal.ofReal K * ∫⁻ ω, w (Y ω) ∂P := by
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hmap : P.map (fun ω => (Y ω, Z ω)) = (P.map Y).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).mp hI
  have hf : Measurable fun p : A × B => ENNReal.ofReal (exp (l * |D p.1 + Φ p|)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp
      (measurable_const.mul (continuous_abs.measurable.comp ((hDm.comp measurable_fst).add hΦ))))
  have hg : Measurable fun p : A × B => w p.1 * ENNReal.ofReal (exp (l * |D p.1 + Φ p|)) :=
    (hw.comp measurable_fst).mul hf
  have hh : Measurable fun y => ENNReal.ofReal (exp (l * D y)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (measurable_const.mul hDm))
  have hfy : ∀ y, Measurable fun z : B => ENNReal.ofReal (exp (l * |D y + Φ (y, z)|)) :=
    fun y => hf.comp measurable_prodMk_left
  have hwh : Measurable fun y => w y * ENNReal.ofReal (exp (l * D y)) := hw.mul hh
  have inner : ∀ y, ∫⁻ z, w y * ENNReal.ofReal (exp (l * |D y + Φ (y, z)|)) ∂(P.map Z) ≤
      ENNReal.ofReal (1 - c * l / 4) * (w y * ENNReal.ofReal (exp (l * D y))) +
        ENNReal.ofReal K * w y := by
    intro y
    obtain ⟨hi, hb⟩ := follow_step (μ := P.map Z) (X := fun z => Φ (y, z)) hκ
      (hΦ.comp measurable_prodMk_left).aemeasurable (hE y) (hK y) (hm y) hl hlk hlc (hD y)
    rw [lintegral_const_mul _ (hfy y),
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (exp_pos _).le)]
    calc w y * ENNReal.ofReal (∫ z, exp (l * |D y + Φ (y, z)|) ∂(P.map Z))
        ≤ w y * (ENNReal.ofReal (1 - c * l / 4) * ENNReal.ofReal (exp (l * D y)) +
            ENNReal.ofReal K) := by
          gcongr
          calc ENNReal.ofReal (∫ z, exp (l * |D y + Φ (y, z)|) ∂(P.map Z))
              ≤ ENNReal.ofReal ((1 - c * l / 4) * exp (l * D y) + K) := ENNReal.ofReal_le_ofReal hb
            _ ≤ ENNReal.ofReal ((1 - c * l / 4) * exp (l * D y)) + ENNReal.ofReal K :=
                ENNReal.ofReal_add_le
            _ = _ := by rw [ENNReal.ofReal_mul' (exp_pos _).le]
      _ = _ := by ring
  calc ∫⁻ ω, w (Y ω) * ENNReal.ofReal (exp (l * |D (Y ω) + Φ (Y ω, Z ω)|)) ∂P
      = ∫⁻ p, w p.1 * ENNReal.ofReal (exp (l * |D p.1 + Φ p|)) ∂(P.map (fun ω => (Y ω, Z ω))) :=
        (lintegral_map hg (hY.prodMk hZ)).symm
    _ = ∫⁻ y, ∫⁻ z, w y * ENNReal.ofReal (exp (l * |D y + Φ (y, z)|)) ∂(P.map Z) ∂(P.map Y) := by
        rw [hmap, lintegral_prod _ hg.aemeasurable]
    _ ≤ ∫⁻ y, (ENNReal.ofReal (1 - c * l / 4) * (w y * ENNReal.ofReal (exp (l * D y))) +
          ENNReal.ofReal K * w y) ∂(P.map Y) := lintegral_mono inner
    _ = ENNReal.ofReal (1 - c * l / 4) * ∫⁻ y, w y * ENNReal.ofReal (exp (l * D y)) ∂(P.map Y) +
          ENNReal.ofReal K * ∫⁻ y, w y ∂(P.map Y) := by
        rw [lintegral_add_left (hwh.const_mul _), lintegral_const_mul _ hwh,
          lintegral_const_mul _ hw]
    _ = _ := by rw [lintegral_map hwh hY, lintegral_map hw hY]

/-! ### Step 3: the staged walk, a selector and an interval length per step -/

section Staged

open Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

variable (Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ) (y : ℕ → ℝ) (x₀ : ℤ) (Ls : ℕ → ℝ)
  (g : ℕ → Time)

/-- The walk of `walk` with the selector Fs k and the cost level Ls k at step k:
stages of different interval lengths, each with its own Directions selector. -/
def walkG : ℕ → Catalogue × (ℕ → ℝ) → ℤ × ℝ
  | 0, _ => (x₀, 0)
  | k + 1, w =>
    let o := stepOut (Fs k) y g k (walkG k w).1 w.1 (w.2 k)
    ((walkG k w).1 + o.1, (walkG k w).2 + max 0 (Ls k - o.2))

variable {Fs y x₀ Ls g}

/-- One selector for every step recovers `walk`. -/
lemma walkG_const (F : Bool → Catalogue × ℝ → ℤ × ℤ) (L : ℝ) (k : ℕ) :
    walkG (fun _ => F) y x₀ (fun _ => L) g k = walk F y x₀ L g k := by
  induction k with
  | zero => rfl
  | succ k ih => funext w; simp only [walkG, walk, ih]

lemma walkG_meas (hF : ∀ k τ, Measurable (Fs k τ)) (k : ℕ) :
    Measurable (walkG Fs y x₀ Ls g k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have ho : Measurable fun w : Catalogue × (ℕ → ℝ) =>
        stepOut (Fs k) y g k (walkG Fs y x₀ Ls g k w).1 w.1 (w.2 k) :=
      (stepOut_meas (hF k) k).comp ((measurable_fst.prodMk ((measurable_pi_apply k).comp
        measurable_snd)).prodMk ih.fst)
    have h1 : Measurable fun q : ℤ × ℤ => q.1 + q.2 := measurable_of_countable _
    have h2 : Measurable fun q : ℤ => max 0 (Ls k - q) := measurable_of_countable _
    exact (h1.comp (ih.fst.prodMk ho.fst)).prodMk (ih.snd.add (h2.comp ho.snd))

lemma walkG_restart {g' : ℕ → Time} {a : Time} {k : ℕ} (hg : ∀ j < k, g j = a + g' j)
    {z : Catalogue} (hz : ∀ i, Monotone (z.1 i)) (u : ℕ → ℝ) :
    ∀ j ≤ k, walkG Fs y x₀ Ls g j (z, u) = walkG Fs y x₀ Ls g' j (resumeAt a z, u) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have e := ih (by omega)
    have hz' : ∀ i, Monotone ((shiftCat (walkG Fs y x₀ Ls g' j (resumeAt a z, u)).1 z).1 i) :=
      fun i => hz _
    simp only [walkG, stepOut, e, hg j (by omega), ← resume_resume hz', shiftCat_resume]

lemma walkG_mask {k : ℕ} (z : Catalogue) (u : ℕ → ℝ) :
    ∀ j ≤ k, walkG Fs y x₀ Ls g j (z, u) = walkG Fs y x₀ Ls g j (z, mask k u) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have e := ih (by omega)
    have hm : mask k u j = u j := by simp [mask, show j < k by omega]
    simp only [walkG, e, hm]

/-- E:tt-follow, one step of the staged walk. Step k < m of the walk: the past is the
record above the cut g k + l_k with the first k coins, the data the record cut
there with coin k (`past_data_indep`); `follow_cond` with `increment_facts`. -/
lemma follow_walkG_step (h : MarkedClocks α P N M)
    {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} (hF : ∀ k τ, Measurable (Fs k τ))
    {g ls : ℕ → Time}
    (hcut : ∀ k τ x x' θ, atCut (ls k) x = atCut (ls k) x' → Fs k τ (x, θ) = Fs k τ (x', θ))
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P) {k : ℕ}
    (htile : ∀ j < k, g k + ls k ≤ g j)
    {c C W lam : ℝ} (hW : 0 < W) (hc : 0 < c)
    (hD : ∀ τ, Integrable (fun ω => ((Fs k τ (record N M ω, U k ω)).1 : ℝ)) P ∧
      c * W ≤ (if τ then (1:ℝ) else -1) * ∫ ω, ((Fs k τ (record N M ω, U k ω)).1 : ℝ) ∂P ∧
      Integrable (fun ω => exp (c * (|((Fs k τ (record N M ω, U k ω)).1 : ℝ)| / W))) P ∧
      ∫ ω, exp (c * (|((Fs k τ (record N M ω, U k ω)).1 : ℝ)| / W)) ∂P ≤ C)
    (hy : |y (k + 1) - y k| ≤ c * W / 2) (hl : 0 < lam) (hlk : lam ≤ c / 2)
    (hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C))) :
    ∫⁻ ω, ENNReal.ofReal (exp (lam * (|y (k + 1) -
        (walkG Fs y x₀ Ls g (k + 1) (record N M ω, fun i => U i ω)).1| / W))) ∂P ≤
      ENNReal.ofReal (1 - c * lam / 4) * ∫⁻ ω, ENNReal.ofReal (exp (lam * (|y k -
        (walkG Fs y x₀ Ls g k (record N M ω, fun i => U i ω)).1| / W))) ∂P +
      ENNReal.ofReal (exp (c ^ 2 / 2) * C) := by
  set a := g k + ls k
  set g' : ℕ → Time := fun j => g j - a
  have hX := record_meas h
  have hV : Measurable fun ω k => U k ω := Measurable.of_eval hUm
  set Yk := fun ω => (resumeAt a (record N M ω), mask k (fun i => U i ω))
  set Zk := fun ω => (atCut a (record N M ω), U k ω)
  set Dfun : Catalogue × (ℕ → ℝ) → ℝ := fun q => |y k - ((walkG Fs y x₀ Ls g' k q).1 : ℝ)| / W
  set ψ : ℤ × ℤ → ℝ := fun r => ((if decide ((r.1 : ℝ) ≤ y k) then (1:ℝ) else -1) *
    (y (k + 1) - y k) - (if decide ((r.1 : ℝ) ≤ y k) then (1:ℝ) else -1) * (r.2 : ℝ)) / W
  set Φ : (Catalogue × (ℕ → ℝ)) × (Catalogue × ℝ) → ℝ := fun q =>
    ψ ((walkG Fs y x₀ Ls g' k q.1).1, (stepOut (Fs k) y g k (walkG Fs y x₀ Ls g' k q.1).1 q.2.1 q.2.2).1)
  have hYm : Measurable Yk := ((resume_meas a).comp hX).prodMk ((mask_meas k).comp hV)
  have hZm : Measurable Zk := ((atCut_meas a).comp hX).prodMk (hUm k)
  have pm : Measurable fun q : (Catalogue × (ℕ → ℝ)) × (Catalogue × ℝ) =>
      (walkG Fs y x₀ Ls g' k q.1).1 := (walkG_meas hF k).fst.comp measurable_fst
  have hDm : Measurable Dfun :=
    (measurable_of_countable fun p : ℤ => |y k - (p : ℝ)| / W).comp (walkG_meas hF k).fst
  have hΦm : Measurable Φ :=
    (measurable_of_countable ψ).comp (pm.prodMk ((stepOut_meas (hF k) k).comp
      (measurable_snd.prodMk pm)).fst)
  have hIk : IndepFun (fun ω => (N ω, M ω)) (U k) P := hXU.comp measurable_id (measurable_pi_apply k)
  have fact := fun q : Catalogue × (ℕ → ℝ) => increment_facts (g := g) (y := y) h (hF k) (hcut k) (hUm k)
    hIk k (walkG Fs y x₀ Ls g' k q).1 hW (hD _) hc.le hy
  have hsm : ∀ q, Measurable fun z : Catalogue × ℝ => Φ (q, z) :=
    fun q => hΦm.comp (measurable_const.prodMk measurable_id)
  have hem : ∀ q, Measurable fun z : Catalogue × ℝ => exp (c * |Φ (q, z)|) := fun q =>
    measurable_exp.comp (measurable_const.mul (continuous_abs.measurable.comp (hsm q)))
  have R := follow_cond hYm hZm (past_data_indep h hUm hUi hXU a k) hDm
    (fun _ => by positivity) hΦm (κ := c) (K := exp (c ^ 2 / 2) * C) hc
    (fun q => by
      rw [integrable_map_measure (hem q).aestronglyMeasurable hZm.aemeasurable]
      exact (fact q).1)
    (fun q => by
      rw [integral_map hZm.aemeasurable (hem q).aestronglyMeasurable]
      exact (fact q).2.1)
    (fun q => by
      rw [integral_map hZm.aemeasurable (hsm q).aestronglyMeasurable]
      exact (fact q).2.2)
    hl hlk hlc
  have mono : ∀ᵐ ω ∂P, ∀ i, Monotone ((record N M ω).1 i) :=
    h.1.2.1.mono fun ω hω i => (hω i).2.1
  have E1 : ∀ᵐ ω ∂P, walkG Fs y x₀ Ls g k (record N M ω, fun i => U i ω) = walkG Fs y x₀ Ls g' k (Yk ω) :=
    mono.mono fun ω hz =>
      (walkG_restart (fun j hj => (add_tsub_cancel_of_le (htile j hj)).symm) hz _ k le_rfl).trans (walkG_mask _ _ k le_rfl)
  calc ∫⁻ ω, ENNReal.ofReal (exp (lam * (|y (k + 1) -
        (walkG Fs y x₀ Ls g (k + 1) (record N M ω, fun i => U i ω)).1| / W))) ∂P
      = ∫⁻ ω, ENNReal.ofReal (exp (lam * |Dfun (Yk ω) + Φ (Yk ω, Zk ω)|)) ∂P := by
        refine lintegral_congr_ae (E1.mono fun ω e => ?_)
        have E2 : stepOut (Fs k) y g k (walkG Fs y x₀ Ls g' k (Yk ω)).1 (atCut a (record N M ω)) (U k ω) =
            stepOut (Fs k) y g k (walkG Fs y x₀ Ls g' k (Yk ω)).1 (record N M ω) (U k ω) :=
          interval_reads_cut (hcut k _) rfl _ _ _
        simp only [walkG, e, Φ, Dfun, ψ, Zk, E2]
        push_cast
        rw [abs_step hW (y k)]
    _ ≤ ENNReal.ofReal (1 - c * lam / 4) * ∫⁻ ω, ENNReal.ofReal (exp (lam * Dfun (Yk ω))) ∂P +
        ENNReal.ofReal (exp (c ^ 2 / 2) * C) := R
    _ = _ := by
        congr 2
        exact lintegral_congr_ae (E1.mono fun ω e => by simp only [Dfun, e])

/-- E:tt-follow, the cost, one step on the clocks: the exponential moment of the
accumulated cost grows by at most the factor C per interval. -/
lemma cost_walkG_step (h : MarkedClocks α P N M)
    {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} (hF : ∀ k τ, Measurable (Fs k τ))
    {g ls : ℕ → Time}
    (hcut : ∀ k τ x x' θ, atCut (ls k) x = atCut (ls k) x' → Fs k τ (x, θ) = Fs k τ (x', θ))
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P) {k : ℕ}
    (htile : ∀ j < k, g k + ls k ≤ g j)
    {b C : ℝ}
    (hC : ∀ τ, Integrable (fun ω => exp (b * max 0 (Ls k -
        ((Fs k τ (record N M ω, U k ω)).2 : ℝ)))) P ∧
      ∫ ω, exp (b * max 0 (Ls k - ((Fs k τ (record N M ω, U k ω)).2 : ℝ))) ∂P ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (exp (b *
        (walkG Fs y x₀ Ls g (k + 1) (record N M ω, fun i => U i ω)).2)) ∂P ≤
      ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (exp (b *
        (walkG Fs y x₀ Ls g k (record N M ω, fun i => U i ω)).2)) ∂P := by
  set a := g k + ls k
  set g' : ℕ → Time := fun j => g j - a
  have hX := record_meas h
  have hV : Measurable fun ω k => U k ω := Measurable.of_eval hUm
  set Yk := fun ω => (resumeAt a (record N M ω), mask k (fun i => U i ω))
  set Zk := fun ω => (atCut a (record N M ω), U k ω)
  set S : Catalogue × (ℕ → ℝ) → ℝ := fun q => b * (walkG Fs y x₀ Ls g' k q).2
  set G : (Catalogue × (ℕ → ℝ)) × (Catalogue × ℝ) → ℝ := fun q =>
    b * max 0 (Ls k - ((stepOut (Fs k) y g k (walkG Fs y x₀ Ls g' k q.1).1 q.2.1 q.2.2).2 : ℝ))
  have hYm : Measurable Yk := ((resume_meas a).comp hX).prodMk ((mask_meas k).comp hV)
  have hZm : Measurable Zk := ((atCut_meas a).comp hX).prodMk (hUm k)
  have pm : Measurable fun q : (Catalogue × (ℕ → ℝ)) × (Catalogue × ℝ) =>
      (walkG Fs y x₀ Ls g' k q.1).1 := (walkG_meas hF k).fst.comp measurable_fst
  have hS : Measurable S := (walkG_meas hF k).snd.const_mul b
  have hG : Measurable G :=
    (measurable_of_countable fun o : ℤ => b * max 0 (Ls k - (o : ℝ))).comp
      ((stepOut_meas (hF k) k).comp (measurable_snd.prodMk pm)).snd
  have hIk : IndepFun (fun ω => (N ω, M ω)) (U k) P := hXU.comp measurable_id (measurable_pi_apply k)
  have hGe : ∀ q, Measurable fun z : Catalogue × ℝ => ENNReal.ofReal (exp (G (q, z))) := fun q =>
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (hG.comp (measurable_const.prodMk measurable_id)))
  have cf := fun q : Catalogue × (ℕ → ℝ) => cost_facts (g := g) (y := y) (L := Ls k) h
    (hF k) (hcut k)
    (hUm k) hIk k (walkG Fs y x₀ Ls g' k q).1 (hC _)
  have R := cost_cond hYm hZm (past_data_indep h hUm hUi hXU a k) hS hG (C := C) (fun q => by
    rw [lintegral_map (hGe q) hZm]
    exact cf q)
  have mono : ∀ᵐ ω ∂P, ∀ i, Monotone ((record N M ω).1 i) :=
    h.1.2.1.mono fun ω hω i => (hω i).2.1
  have E1 : ∀ᵐ ω ∂P, walkG Fs y x₀ Ls g k (record N M ω, fun i => U i ω) = walkG Fs y x₀ Ls g' k (Yk ω) :=
    mono.mono fun ω hz =>
      (walkG_restart (fun j hj => (add_tsub_cancel_of_le (htile j hj)).symm) hz _ k le_rfl).trans (walkG_mask _ _ k le_rfl)
  calc ∫⁻ ω, ENNReal.ofReal (exp (b * (walkG Fs y x₀ Ls g (k + 1) (record N M ω, fun i => U i ω)).2)) ∂P
      = ∫⁻ ω, ENNReal.ofReal (exp (S (Yk ω) + G (Yk ω, Zk ω))) ∂P := by
        refine lintegral_congr_ae (E1.mono fun ω e => ?_)
        have E2 : stepOut (Fs k) y g k (walkG Fs y x₀ Ls g' k (Yk ω)).1 (atCut a (record N M ω)) (U k ω) =
            stepOut (Fs k) y g k (walkG Fs y x₀ Ls g' k (Yk ω)).1 (record N M ω) (U k ω) :=
          interval_reads_cut (hcut k _) rfl _ _ _
        simp only [walkG, e, S, G, Zk, E2, mul_add]
    _ ≤ ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (exp (S (Yk ω))) ∂P := R
    _ = _ := by
        congr 1
        exact lintegral_congr_ae (E1.mono fun ω e => by simp only [S, e])

/-! ### Step 4: the stage bound -/

/-- `follow_walkG_step` with a weight φ of the walk at an earlier step k₀ ≤ k (e.g. the
indicator of the good start of a stage): `follow_cond_weighted` in place of `follow_cond`.
The weight is a function of the past at the cut of step k, by `walkG_restart`. -/
lemma follow_walkG_step_weighted (h : MarkedClocks α P N M)
    {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} (hF : ∀ k τ, Measurable (Fs k τ))
    {g ls : ℕ → Time}
    (hcut : ∀ k τ x x' θ, atCut (ls k) x = atCut (ls k) x' → Fs k τ (x, θ) = Fs k τ (x', θ))
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P) {k₀ k : ℕ} (hk : k₀ ≤ k)
    {φ : ℤ × ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (htile : ∀ j < k, g k + ls k ≤ g j)
    {c C W lam : ℝ} (hW : 0 < W) (hc : 0 < c)
    (hD : ∀ τ, Integrable (fun ω => ((Fs k τ (record N M ω, U k ω)).1 : ℝ)) P ∧
      c * W ≤ (if τ then (1:ℝ) else -1) * ∫ ω, ((Fs k τ (record N M ω, U k ω)).1 : ℝ) ∂P ∧
      Integrable (fun ω => exp (c * (|((Fs k τ (record N M ω, U k ω)).1 : ℝ)| / W))) P ∧
      ∫ ω, exp (c * (|((Fs k τ (record N M ω, U k ω)).1 : ℝ)| / W)) ∂P ≤ C)
    (hy : |y (k + 1) - y k| ≤ c * W / 2) (hl : 0 < lam) (hlk : lam ≤ c / 2)
    (hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C))) :
    ∫⁻ ω, φ (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)) *
        ENNReal.ofReal (exp (lam * (|y (k + 1) -
        (walkG Fs y x₀ Ls g (k + 1) (record N M ω, fun i => U i ω)).1| / W))) ∂P ≤
      ENNReal.ofReal (1 - c * lam / 4) *
        ∫⁻ ω, φ (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)) *
          ENNReal.ofReal (exp (lam * (|y k -
          (walkG Fs y x₀ Ls g k (record N M ω, fun i => U i ω)).1| / W))) ∂P +
      ENNReal.ofReal (exp (c ^ 2 / 2) * C) *
        ∫⁻ ω, φ (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)) ∂P := by
  set a := g k + ls k
  set g' : ℕ → Time := fun j => g j - a
  have hX := record_meas h
  have hV : Measurable fun ω k => U k ω := Measurable.of_eval hUm
  set Yk := fun ω => (resumeAt a (record N M ω), mask k (fun i => U i ω))
  set Zk := fun ω => (atCut a (record N M ω), U k ω)
  set Dfun : Catalogue × (ℕ → ℝ) → ℝ := fun q => |y k - ((walkG Fs y x₀ Ls g' k q).1 : ℝ)| / W
  set wf : Catalogue × (ℕ → ℝ) → ℝ≥0∞ := fun q => φ (walkG Fs y x₀ Ls g' k₀ q)
  set ψ : ℤ × ℤ → ℝ := fun r => ((if decide ((r.1 : ℝ) ≤ y k) then (1:ℝ) else -1) *
    (y (k + 1) - y k) - (if decide ((r.1 : ℝ) ≤ y k) then (1:ℝ) else -1) * (r.2 : ℝ)) / W
  set Φ : (Catalogue × (ℕ → ℝ)) × (Catalogue × ℝ) → ℝ := fun q =>
    ψ ((walkG Fs y x₀ Ls g' k q.1).1, (stepOut (Fs k) y g k (walkG Fs y x₀ Ls g' k q.1).1 q.2.1 q.2.2).1)
  have hYm : Measurable Yk := ((resume_meas a).comp hX).prodMk ((mask_meas k).comp hV)
  have hZm : Measurable Zk := ((atCut_meas a).comp hX).prodMk (hUm k)
  have pm : Measurable fun q : (Catalogue × (ℕ → ℝ)) × (Catalogue × ℝ) =>
      (walkG Fs y x₀ Ls g' k q.1).1 := (walkG_meas hF k).fst.comp measurable_fst
  have hDm : Measurable Dfun :=
    (measurable_of_countable fun p : ℤ => |y k - (p : ℝ)| / W).comp (walkG_meas hF k).fst
  have hwm : Measurable wf := hφ.comp (walkG_meas hF k₀)
  have hΦm : Measurable Φ :=
    (measurable_of_countable ψ).comp (pm.prodMk ((stepOut_meas (hF k) k).comp
      (measurable_snd.prodMk pm)).fst)
  have hIk : IndepFun (fun ω => (N ω, M ω)) (U k) P := hXU.comp measurable_id (measurable_pi_apply k)
  have fact := fun q : Catalogue × (ℕ → ℝ) => increment_facts (g := g) (y := y) h (hF k) (hcut k) (hUm k)
    hIk k (walkG Fs y x₀ Ls g' k q).1 hW (hD _) hc.le hy
  have hsm : ∀ q, Measurable fun z : Catalogue × ℝ => Φ (q, z) :=
    fun q => hΦm.comp (measurable_const.prodMk measurable_id)
  have hem : ∀ q, Measurable fun z : Catalogue × ℝ => exp (c * |Φ (q, z)|) := fun q =>
    measurable_exp.comp (measurable_const.mul (continuous_abs.measurable.comp (hsm q)))
  have R := follow_cond_weighted hYm hZm (past_data_indep h hUm hUi hXU a k) hDm
    (fun _ => by positivity) hwm hΦm (κ := c) (K := exp (c ^ 2 / 2) * C) hc
    (fun q => by
      rw [integrable_map_measure (hem q).aestronglyMeasurable hZm.aemeasurable]
      exact (fact q).1)
    (fun q => by
      rw [integral_map hZm.aemeasurable (hem q).aestronglyMeasurable]
      exact (fact q).2.1)
    (fun q => by
      rw [integral_map hZm.aemeasurable (hsm q).aestronglyMeasurable]
      exact (fact q).2.2)
    hl hlk hlc
  have mono : ∀ᵐ ω ∂P, ∀ i, Monotone ((record N M ω).1 i) :=
    h.1.2.1.mono fun ω hω i => (hω i).2.1
  have E1 : ∀ᵐ ω ∂P, ∀ j ≤ k,
      walkG Fs y x₀ Ls g j (record N M ω, fun i => U i ω) = walkG Fs y x₀ Ls g' j (Yk ω) :=
    mono.mono fun ω hz j hj =>
      (walkG_restart (fun j hj => (add_tsub_cancel_of_le (htile j hj)).symm) hz _ j hj).trans
        (walkG_mask _ _ j hj)
  calc ∫⁻ ω, φ (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)) *
        ENNReal.ofReal (exp (lam * (|y (k + 1) -
        (walkG Fs y x₀ Ls g (k + 1) (record N M ω, fun i => U i ω)).1| / W))) ∂P
      = ∫⁻ ω, wf (Yk ω) * ENNReal.ofReal (exp (lam * |Dfun (Yk ω) + Φ (Yk ω, Zk ω)|)) ∂P := by
        refine lintegral_congr_ae (E1.mono fun ω e => ?_)
        have E2 : stepOut (Fs k) y g k (walkG Fs y x₀ Ls g' k (Yk ω)).1 (atCut a (record N M ω)) (U k ω) =
            stepOut (Fs k) y g k (walkG Fs y x₀ Ls g' k (Yk ω)).1 (record N M ω) (U k ω) :=
          interval_reads_cut (hcut k _) rfl _ _ _
        simp only [walkG, e k le_rfl, e k₀ hk, wf, Φ, Dfun, ψ, Zk, E2]
        push_cast
        rw [abs_step hW (y k)]
    _ ≤ ENNReal.ofReal (1 - c * lam / 4) *
          ∫⁻ ω, wf (Yk ω) * ENNReal.ofReal (exp (lam * Dfun (Yk ω))) ∂P +
        ENNReal.ofReal (exp (c ^ 2 / 2) * C) * ∫⁻ ω, wf (Yk ω) ∂P := R
    _ = _ := by
        congr 2
        · exact lintegral_congr_ae (E1.mono fun ω e => by simp only [wf, Dfun, e k le_rfl, e k₀ hk])
        · exact lintegral_congr_ae (E1.mono fun ω e => by simp only [wf, e k₀ hk])

/-- E:tt-follow over one stage: the m steps k₀, …, k₀ + m - 1 share W and the
constants of `follow_walkG_step`; with a weight φ of the walk at the stage start
k₀ the weighted moment contracts by ρ^m up to K(1 - ρ)⁻¹ times the weight. -/
lemma follow_stage (h : MarkedClocks α P N M)
    {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} (hF : ∀ k τ, Measurable (Fs k τ))
    {g ls : ℕ → Time}
    (hcut : ∀ k τ x x' θ, atCut (ls k) x = atCut (ls k) x' → Fs k τ (x, θ) = Fs k τ (x', θ))
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P) {k₀ m : ℕ}
    {φ : ℤ × ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (htile : ∀ i < m, ∀ j < k₀ + i, g (k₀ + i) + ls (k₀ + i) ≤ g j)
    {c C W lam : ℝ} (hW : 0 < W) (hc : 0 < c)
    (hD : ∀ i < m, ∀ τ, Integrable (fun ω => ((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).1 : ℝ)) P ∧
      c * W ≤ (if τ then (1:ℝ) else -1) *
        ∫ ω, ((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).1 : ℝ) ∂P ∧
      Integrable (fun ω => exp (c * (|((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).1 : ℝ)| / W))) P ∧
      ∫ ω, exp (c * (|((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).1 : ℝ)| / W)) ∂P ≤ C)
    (hy : ∀ i < m, |y (k₀ + i + 1) - y (k₀ + i)| ≤ c * W / 2) (hl : 0 < lam) (hlk : lam ≤ c / 2)
    (hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C))) :
    ∫⁻ ω, φ (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)) *
        ENNReal.ofReal (exp (lam * (|y (k₀ + m) -
        (walkG Fs y x₀ Ls g (k₀ + m) (record N M ω, fun i => U i ω)).1| / W))) ∂P ≤
      ENNReal.ofReal (1 - c * lam / 4) ^ m *
        ∫⁻ ω, φ (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)) *
          ENNReal.ofReal (exp (lam * (|y k₀ -
          (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)).1| / W))) ∂P +
      ENNReal.ofReal (exp (c ^ 2 / 2) * C) *
        (∫⁻ ω, φ (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)) ∂P) *
        (1 - ENNReal.ofReal (1 - c * lam / 4))⁻¹ := by
  have := iterate_bound_le (m := m) (ρ := ENNReal.ofReal (1 - c * lam / 4))
    (K := ENNReal.ofReal (exp (c ^ 2 / 2) * C) *
      ∫⁻ ω, φ (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)) ∂P)
    (a := fun j => ∫⁻ ω, φ (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)) *
        ENNReal.ofReal (exp (lam * (|y (k₀ + j) -
        (walkG Fs y x₀ Ls g (k₀ + j) (record N M ω, fun i => U i ω)).1| / W))) ∂P)
    (fun i hi => follow_walkG_step_weighted h hF hcut hUm hUi hXU (Nat.le_add_right k₀ i) hφ
      (htile i hi) hW hc (hD i hi) (hy i hi) hl hlk hlc)
  simpa only [add_zero] using this

/-- Markov after one stage: on the good start {distance ≤ R at k₀}, the distance at
k₀ + m exceeds r with probability at most e^{-λr/W}(ρ^m e^{λR/W} + K(1 - ρ)⁻¹).
The event is measurable (the walk is), so this is a plain measure bound. -/
lemma stage_markov (h : MarkedClocks α P N M)
    {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} (hF : ∀ k τ, Measurable (Fs k τ))
    {g ls : ℕ → Time}
    (hcut : ∀ k τ x x' θ, atCut (ls k) x = atCut (ls k) x' → Fs k τ (x, θ) = Fs k τ (x', θ))
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P) {k₀ m : ℕ}
    (htile : ∀ i < m, ∀ j < k₀ + i, g (k₀ + i) + ls (k₀ + i) ≤ g j)
    {c C W lam : ℝ} (hW : 0 < W) (hc : 0 < c)
    (hD : ∀ i < m, ∀ τ, Integrable (fun ω => ((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).1 : ℝ)) P ∧
      c * W ≤ (if τ then (1:ℝ) else -1) *
        ∫ ω, ((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).1 : ℝ) ∂P ∧
      Integrable (fun ω => exp (c * (|((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).1 : ℝ)| / W))) P ∧
      ∫ ω, exp (c * (|((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).1 : ℝ)| / W)) ∂P ≤ C)
    (hy : ∀ i < m, |y (k₀ + i + 1) - y (k₀ + i)| ≤ c * W / 2) (hl : 0 < lam) (hlk : lam ≤ c / 2)
    (hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C))) (R r : ℝ) :
    P {ω | |y k₀ - (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)).1| ≤ R ∧
        r ≤ |y (k₀ + m) - (walkG Fs y x₀ Ls g (k₀ + m) (record N M ω, fun i => U i ω)).1|} *
      ENNReal.ofReal (exp (lam * (r / W))) ≤
    ENNReal.ofReal (1 - c * lam / 4) ^ m * ENNReal.ofReal (exp (lam * (R / W))) +
      ENNReal.ofReal (exp (c ^ 2 / 2) * C) * (1 - ENNReal.ofReal (1 - c * lam / 4))⁻¹ := by
  set G : Set (ℤ × ℝ) := {p | |y k₀ - (p.1 : ℝ)| ≤ R}
  have hG : MeasurableSet G :=
    (MeasurableSet.of_discrete (s := {z : ℤ | |y k₀ - (z : ℝ)| ≤ R})).preimage measurable_fst
  set φ : ℤ × ℝ → ℝ≥0∞ := G.indicator 1
  have hφ : Measurable φ := measurable_one.indicator hG
  have S := follow_stage (x₀ := x₀) (Ls := Ls) h hF hcut hUm hUi hXU hφ htile hW hc hD hy hl hlk hlc
  set wk := fun j ω => walkG Fs y x₀ Ls g j (record N M ω, fun i => U i ω) with hwk
  have hwm : ∀ j, Measurable (wk j) := fun j =>
    (walkG_meas hF j).comp ((record_meas h).prodMk (Measurable.of_eval hUm))
  set f := fun ω => φ (wk k₀ ω) *
    ENNReal.ofReal (exp (lam * (|y (k₀ + m) - (wk (k₀ + m) ω).1| / W)))
  have hf : Measurable f := (hφ.comp (hwm k₀)).mul (ENNReal.measurable_ofReal.comp
    (measurable_exp.comp (measurable_const.mul ((measurable_of_countable
      (fun p : ℤ => |y (k₀ + m) - (p : ℝ)| / W)).comp (hwm (k₀ + m)).fst))))
  have sub : {ω | |y k₀ - (wk k₀ ω).1| ≤ R ∧ r ≤ |y (k₀ + m) - (wk (k₀ + m) ω).1|} ⊆
      {ω | ENNReal.ofReal (exp (lam * (r / W))) ≤ f ω} := by
    rintro ω ⟨h1, h2⟩
    have hm : wk k₀ ω ∈ G := h1
    simp only [Set.mem_ofPred_eq, f, φ, Set.indicator_of_mem hm, Pi.one_apply, one_mul]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hW.le) hl.le))
  have first : ∫⁻ ω, φ (wk k₀ ω) * ENNReal.ofReal (exp (lam * (|y k₀ - (wk k₀ ω).1| / W))) ∂P ≤
      ENNReal.ofReal (exp (lam * (R / W))) := by
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (exp (lam * (R / W))) ∂P := lintegral_mono fun ω => by
            by_cases hm : wk k₀ ω ∈ G
            · simp only [φ, Set.indicator_of_mem hm, Pi.one_apply, one_mul]
              exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hW.le) hl.le))
            · simp [φ, Set.indicator_of_notMem hm]
      _ = _ := by simp
  have second : ∫⁻ ω, φ (wk k₀ ω) ∂P ≤ 1 := by
    calc _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P := lintegral_mono fun ω => by
            by_cases hm : wk k₀ ω ∈ G
            · simp [φ, Set.indicator_of_mem hm]
            · simp [φ, Set.indicator_of_notMem hm]
      _ = 1 := by simp
  calc P {ω | |y k₀ - (wk k₀ ω).1| ≤ R ∧ r ≤ |y (k₀ + m) - (wk (k₀ + m) ω).1|} *
        ENNReal.ofReal (exp (lam * (r / W)))
      ≤ ENNReal.ofReal (exp (lam * (r / W))) *
          P {ω | ENNReal.ofReal (exp (lam * (r / W))) ≤ f ω} := by
        rw [mul_comm]; gcongr
    _ ≤ ∫⁻ ω, f ω ∂P := mul_meas_ge_le_lintegral₀ hf.aemeasurable _
    _ ≤ _ := S
    _ ≤ ENNReal.ofReal (1 - c * lam / 4) ^ m * ENNReal.ofReal (exp (lam * (R / W))) +
        ENNReal.ofReal (exp (c ^ 2 / 2) * C) * 1 * (1 - ENNReal.ofReal (1 - c * lam / 4))⁻¹ := by
        gcongr
    _ = _ := by rw [mul_one]

/-- `cost_walkG_step` measured from the stage start k₀ ≤ k: the exponential moment of
the cost accumulated since k₀ grows by at most the factor C per step. Both costs are
functions of the past at the cut of step k (`walkG_restart`), so `cost_cond` applies
with S the difference. -/
lemma cost_walkG_step_from (h : MarkedClocks α P N M)
    {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} (hF : ∀ k τ, Measurable (Fs k τ))
    {g ls : ℕ → Time}
    (hcut : ∀ k τ x x' θ, atCut (ls k) x = atCut (ls k) x' → Fs k τ (x, θ) = Fs k τ (x', θ))
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P) {k₀ k : ℕ} (hk : k₀ ≤ k)
    (htile : ∀ j < k, g k + ls k ≤ g j)
    {b C : ℝ}
    (hC : ∀ τ, Integrable (fun ω => exp (b * max 0 (Ls k -
        ((Fs k τ (record N M ω, U k ω)).2 : ℝ)))) P ∧
      ∫ ω, exp (b * max 0 (Ls k - ((Fs k τ (record N M ω, U k ω)).2 : ℝ))) ∂P ≤ C) :
    ∫⁻ ω, ENNReal.ofReal (exp (b *
        ((walkG Fs y x₀ Ls g (k + 1) (record N M ω, fun i => U i ω)).2 -
          (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)).2))) ∂P ≤
      ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (exp (b *
        ((walkG Fs y x₀ Ls g k (record N M ω, fun i => U i ω)).2 -
          (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)).2))) ∂P := by
  set a := g k + ls k
  set g' : ℕ → Time := fun j => g j - a
  have hX := record_meas h
  have hV : Measurable fun ω k => U k ω := Measurable.of_eval hUm
  set Yk := fun ω => (resumeAt a (record N M ω), mask k (fun i => U i ω))
  set Zk := fun ω => (atCut a (record N M ω), U k ω)
  set S : Catalogue × (ℕ → ℝ) → ℝ := fun q =>
    b * ((walkG Fs y x₀ Ls g' k q).2 - (walkG Fs y x₀ Ls g' k₀ q).2)
  set G : (Catalogue × (ℕ → ℝ)) × (Catalogue × ℝ) → ℝ := fun q =>
    b * max 0 (Ls k - ((stepOut (Fs k) y g k (walkG Fs y x₀ Ls g' k q.1).1 q.2.1 q.2.2).2 : ℝ))
  have hYm : Measurable Yk := ((resume_meas a).comp hX).prodMk ((mask_meas k).comp hV)
  have hZm : Measurable Zk := ((atCut_meas a).comp hX).prodMk (hUm k)
  have pm : Measurable fun q : (Catalogue × (ℕ → ℝ)) × (Catalogue × ℝ) =>
      (walkG Fs y x₀ Ls g' k q.1).1 := (walkG_meas hF k).fst.comp measurable_fst
  have hS : Measurable S := ((walkG_meas hF k).snd.sub (walkG_meas hF k₀).snd).const_mul b
  have hG : Measurable G :=
    (measurable_of_countable fun o : ℤ => b * max 0 (Ls k - (o : ℝ))).comp
      ((stepOut_meas (hF k) k).comp (measurable_snd.prodMk pm)).snd
  have hIk : IndepFun (fun ω => (N ω, M ω)) (U k) P := hXU.comp measurable_id (measurable_pi_apply k)
  have hGe : ∀ q, Measurable fun z : Catalogue × ℝ => ENNReal.ofReal (exp (G (q, z))) := fun q =>
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (hG.comp (measurable_const.prodMk measurable_id)))
  have cf := fun q : Catalogue × (ℕ → ℝ) => cost_facts (g := g) (y := y) (L := Ls k) h
    (hF k) (hcut k)
    (hUm k) hIk k (walkG Fs y x₀ Ls g' k q).1 (hC _)
  have R := cost_cond hYm hZm (past_data_indep h hUm hUi hXU a k) hS hG (C := C) (fun q => by
    rw [lintegral_map (hGe q) hZm]
    exact cf q)
  have mono : ∀ᵐ ω ∂P, ∀ i, Monotone ((record N M ω).1 i) :=
    h.1.2.1.mono fun ω hω i => (hω i).2.1
  have E1 : ∀ᵐ ω ∂P, ∀ j ≤ k,
      walkG Fs y x₀ Ls g j (record N M ω, fun i => U i ω) = walkG Fs y x₀ Ls g' j (Yk ω) :=
    mono.mono fun ω hz j hj =>
      (walkG_restart (fun j hj => (add_tsub_cancel_of_le (htile j hj)).symm) hz _ j hj).trans
        (walkG_mask _ _ j hj)
  calc ∫⁻ ω, ENNReal.ofReal (exp (b *
        ((walkG Fs y x₀ Ls g (k + 1) (record N M ω, fun i => U i ω)).2 -
          (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)).2))) ∂P
      = ∫⁻ ω, ENNReal.ofReal (exp (S (Yk ω) + G (Yk ω, Zk ω))) ∂P := by
        refine lintegral_congr_ae (E1.mono fun ω e => ?_)
        have E2 : stepOut (Fs k) y g k (walkG Fs y x₀ Ls g' k (Yk ω)).1 (atCut a (record N M ω)) (U k ω) =
            stepOut (Fs k) y g k (walkG Fs y x₀ Ls g' k (Yk ω)).1 (record N M ω) (U k ω) :=
          interval_reads_cut (hcut k _) rfl _ _ _
        simp only [walkG, e k le_rfl, e k₀ hk, S, G, Zk, E2]
        congr 2
        ring
    _ ≤ ENNReal.ofReal C * ∫⁻ ω, ENNReal.ofReal (exp (S (Yk ω))) ∂P := R
    _ = _ := by
        congr 1
        exact lintegral_congr_ae (E1.mono fun ω e => by simp only [S, e k le_rfl, e k₀ hk])

/-- E:tt-follow, second line, over one stage: the cost accumulated in the m steps
from k₀ exceeds T with probability at most C^m e^{-bT} (Markov; measurable event). -/
lemma cost_stage (h : MarkedClocks α P N M)
    {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} (hF : ∀ k τ, Measurable (Fs k τ))
    {g ls : ℕ → Time}
    (hcut : ∀ k τ x x' θ, atCut (ls k) x = atCut (ls k) x' → Fs k τ (x, θ) = Fs k τ (x', θ))
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P) {k₀ m : ℕ}
    (htile : ∀ i < m, ∀ j < k₀ + i, g (k₀ + i) + ls (k₀ + i) ≤ g j)
    {b C : ℝ} (hb : 0 < b)
    (hC : ∀ i < m, ∀ τ, Integrable (fun ω => exp (b * max 0 (Ls (k₀ + i) -
        ((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).2 : ℝ)))) P ∧
      ∫ ω, exp (b * max 0 (Ls (k₀ + i) - ((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).2 : ℝ))) ∂P
        ≤ C) (T : ℝ) :
    P {ω | T ≤ (walkG Fs y x₀ Ls g (k₀ + m) (record N M ω, fun i => U i ω)).2 -
        (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)).2} ≤
      ENNReal.ofReal C ^ m * ENNReal.ofReal (exp (-(b * T))) := by
  set cst := fun j ω => (walkG Fs y x₀ Ls g (k₀ + j) (record N M ω, fun i => U i ω)).2 -
    (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)).2 with hcst
  have mom := iterate_bound_le (m := m) (ρ := ENNReal.ofReal C) (K := 0)
    (a := fun j => ∫⁻ ω, ENNReal.ofReal (exp (b * cst j ω)) ∂P)
    (fun i hi => by
      simpa [hcst, add_assoc] using cost_walkG_step_from (y := y) (x₀ := x₀) (Ls := Ls) h hF hcut
        hUm hUi hXU (Nat.le_add_right k₀ i) (htile i hi) (hC i hi))
  simp only [hcst, add_zero, sub_self, mul_zero, exp_zero, ENNReal.ofReal_one, lintegral_const,
    measure_univ, mul_one, zero_mul] at mom
  have hwm : ∀ j, Measurable fun ω => walkG Fs y x₀ Ls g j (record N M ω, fun i => U i ω) :=
    fun j => (walkG_meas hF j).comp ((record_meas h).prodMk (Measurable.of_eval hUm))
  have hm : Measurable fun ω => ENNReal.ofReal (exp (b * cst m ω)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (measurable_const.mul
      ((hwm (k₀ + m)).snd.sub (hwm k₀).snd)))
  set ε := ENNReal.ofReal (exp (b * T))
  have hε0 : ε ≠ 0 := by simp [ε, exp_pos]
  have hεt : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have mk := mul_meas_ge_le_lintegral₀ (μ := P) hm.aemeasurable ε
  have sub : {ω | T ≤ cst m ω} ⊆ {ω | ε ≤ ENNReal.ofReal (exp (b * cst m ω))} := fun ω hω =>
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hb.le))
  have hinv : ε⁻¹ = ENNReal.ofReal (exp (-(b * T))) := by
    rw [exp_neg, ENNReal.ofReal_inv_of_pos (exp_pos _)]
  calc P {ω | T ≤ cst m ω}
      ≤ ε⁻¹ * (ε * P {ω | T ≤ cst m ω}) := by rw [ENNReal.inv_mul_cancel_left hε0 hεt]
    _ ≤ ε⁻¹ * ENNReal.ofReal C ^ m := by
        gcongr
        exact (mul_le_mul' le_rfl (measure_mono sub)).trans (mk.trans mom)
    _ = ENNReal.ofReal C ^ m * ENNReal.ofReal (exp (-(b * T))) := by rw [hinv, mul_comm]

/-- `stage_markov` once the start radius is small against the stage length,
R/W ≤ c m/4: then ρ^m e^{λR/W} ≤ 1 and the stage fails (good start, end beyond r)
with probability at most (1 + K(1 - ρ)⁻¹) e^{-λr/W}. -/
lemma stage_fail (h : MarkedClocks α P N M)
    {Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ} (hF : ∀ k τ, Measurable (Fs k τ))
    {g ls : ℕ → Time}
    (hcut : ∀ k τ x x' θ, atCut (ls k) x = atCut (ls k) x' → Fs k τ (x, θ) = Fs k τ (x', θ))
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P) {k₀ m : ℕ}
    (htile : ∀ i < m, ∀ j < k₀ + i, g (k₀ + i) + ls (k₀ + i) ≤ g j)
    {c C W lam : ℝ} (hW : 0 < W) (hc : 0 < c)
    (hD : ∀ i < m, ∀ τ, Integrable (fun ω => ((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).1 : ℝ)) P ∧
      c * W ≤ (if τ then (1:ℝ) else -1) *
        ∫ ω, ((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).1 : ℝ) ∂P ∧
      Integrable (fun ω => exp (c * (|((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).1 : ℝ)| / W))) P ∧
      ∫ ω, exp (c * (|((Fs (k₀ + i) τ (record N M ω, U (k₀ + i) ω)).1 : ℝ)| / W)) ∂P ≤ C)
    (hy : ∀ i < m, |y (k₀ + i + 1) - y (k₀ + i)| ≤ c * W / 2) (hl : 0 < lam) (hlk : lam ≤ c / 2)
    (hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C))) {R : ℝ} (hRm : R / W ≤ c * m / 4)
    (r : ℝ) :
    P {ω | |y k₀ - (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)).1| ≤ R ∧
        r ≤ |y (k₀ + m) - (walkG Fs y x₀ Ls g (k₀ + m) (record N M ω, fun i => U i ω)).1|} ≤
    (1 + ENNReal.ofReal (exp (c ^ 2 / 2) * C) * (1 - ENNReal.ofReal (1 - c * lam / 4))⁻¹) *
      ENNReal.ofReal (exp (-(lam * (r / W)))) := by
  have Mk := stage_markov (x₀ := x₀) (Ls := Ls) h hF hcut hUm hUi hXU htile hW hc hD hy hl hlk
    hlc R r
  have h1 : ENNReal.ofReal (1 - c * lam / 4) ^ m * ENNReal.ofReal (exp (lam * (R / W))) ≤ 1 := by
    calc ENNReal.ofReal (1 - c * lam / 4) ^ m * ENNReal.ofReal (exp (lam * (R / W)))
        ≤ ENNReal.ofReal (exp (-(c * lam / 4))) ^ m * ENNReal.ofReal (exp (lam * (R / W))) := by
          gcongr; exact one_sub_le_exp_neg _
      _ = ENNReal.ofReal (exp (m * (-(c * lam / 4)) + lam * (R / W))) := by
          rw [← ENNReal.ofReal_pow (exp_pos _).le, ← Real.exp_natCast_mul,
            ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      _ ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
          nlinarith [mul_le_mul_of_nonneg_left hRm hl.le]
  set x := lam * (r / W)
  calc P {ω | |y k₀ - (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)).1| ≤ R ∧
        r ≤ |y (k₀ + m) - (walkG Fs y x₀ Ls g (k₀ + m) (record N M ω, fun i => U i ω)).1|}
      = P {ω | |y k₀ - (walkG Fs y x₀ Ls g k₀ (record N M ω, fun i => U i ω)).1| ≤ R ∧
          r ≤ |y (k₀ + m) - (walkG Fs y x₀ Ls g (k₀ + m) (record N M ω, fun i => U i ω)).1|} *
          ENNReal.ofReal (exp x) * ENNReal.ofReal (exp (-x)) := by
        rw [mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero,
          ENNReal.ofReal_one, mul_one]
    _ ≤ _ := by
        gcongr
        exact Mk.trans (by gcongr)

end Staged

/-! ### Step 4: the scale arithmetic (E:tt-R) -/

section Scales

/-- E:tt-R squared, upper: the displacement scale grows at most like the power 2b. -/
lemma ratio_sq_up {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {l h : ℝ} (hl : t₀ ≤ l)
    (hlh : l ≤ h) : B h ^ 2 / B l ^ 2 ≤ R ^ 2 * (h / l) ^ (2 * b) := by
  obtain ⟨ht0, -, -, -, -, hpos, -, hrat⟩ := hR
  have q := (hrat l h hl hlh).2.1
  have hl0 : 0 < l := by linarith
  have hq : 0 ≤ (h / l) := div_nonneg (by linarith) hl0.le
  have hB : 0 < B h / B l := div_pos (hpos h (hl.trans hlh)) (hpos l hl)
  rw [← div_pow]
  calc (B h / B l) ^ 2 ≤ (R * (h / l) ^ b) ^ 2 := pow_le_pow_left₀ hB.le q 2
    _ = R ^ 2 * (h / l) ^ (2 * b) := by
        rw [mul_pow, ← Real.rpow_natCast ((h / l) ^ b) 2, ← Real.rpow_mul hq]
        norm_num [mul_comm]

/-- E:tt-R squared, lower: the displacement scale grows at least like the power 2a. -/
lemma ratio_sq_down {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {l h : ℝ} (hl : t₀ ≤ l)
    (hlh : l ≤ h) : (h / l) ^ (2 * a) / R ^ 2 ≤ B h ^ 2 / B l ^ 2 := by
  obtain ⟨ht0, -, -, -, hR1, -, -, hrat⟩ := hR
  have q := (hrat l h hl hlh).1
  have hl0 : 0 < l := by linarith
  have hq : 0 ≤ (h / l) := div_nonneg (by linarith) hl0.le
  rw [← div_pow]
  calc (h / l) ^ (2 * a) / R ^ 2 = ((h / l) ^ a / R) ^ 2 := by
        rw [div_pow, ← Real.rpow_natCast ((h / l) ^ a) 2, ← Real.rpow_mul hq]
        norm_num [mul_comm]
    _ ≤ (B h / B l) ^ 2 := pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg hq _) (by linarith)) q 2

/-- The start radius is o(m): since 2b < 1, A (2m)^{2b} ≤ c m/4 for all m ≥ m₀. -/
lemma stage_rate {A c b : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hb : b < 1 / 2) :
    ∃ m₀ : ℝ, 1 ≤ m₀ ∧ ∀ m : ℝ, m₀ ≤ m → A * (2 * m) ^ (2 * b) ≤ c * m / 4 := by
  set e := 1 - 2 * b
  have he : 0 < e := by simp only [e]; linarith
  set X := 4 * A * 2 ^ (2 * b) / c
  have hX : 0 ≤ X := by positivity
  refine ⟨max 1 (X ^ e⁻¹), le_max_left _ _, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm0 : 0 < m := by linarith
  have hXm : X ≤ m ^ e := by
    calc X = (X ^ e⁻¹) ^ e := (Real.rpow_inv_rpow hX he.ne').symm
      _ ≤ m ^ e := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hm) he.le
  have split : m = m ^ (2 * b) * m ^ e := by
    rw [← Real.rpow_add hm0]; simp [e]
  have h2 : (2 * m) ^ (2 * b) = 2 ^ (2 * b) * m ^ (2 * b) :=
    Real.mul_rpow (by norm_num) hm0.le
  have hp : 0 < m ^ (2 * b) := Real.rpow_pos_of_pos hm0 _
  have hp2 : 0 < (2 : ℝ) ^ (2 * b) := by positivity
  have key : A * 2 ^ (2 * b) ≤ c / 4 * m ^ e := by
    have : X * c / 4 = A * 2 ^ (2 * b) := by
      simp only [X]; field_simp
    rw [← this]
    have := mul_le_mul_of_nonneg_right hXm (by positivity : 0 ≤ c / 4)
    linarith
  calc A * (2 * m) ^ (2 * b) = (A * 2 ^ (2 * b)) * m ^ (2 * b) := by rw [h2]; ring
    _ ≤ (c / 4 * m ^ e) * m ^ (2 * b) := mul_le_mul_of_nonneg_right key hp.le
    _ = c * m / 4 := by
        conv_rhs => rw [split]
        ring

/-- One stage of length h = 2ml under E:tt-R, in units W = B(l)²: the start radius
D B(h)² is at most D R² (2m)^{2b} W and the end radius D B(ml)² at least D m^{2a} W/R². -/
lemma stage_scales {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {l m D : ℝ}
    (hl : t₀ ≤ l) (hm : 1 ≤ m) (hD : 0 ≤ D) :
    D * B (2 * m * l) ^ 2 / B l ^ 2 ≤ D * R ^ 2 * (2 * m) ^ (2 * b) ∧
      D * m ^ (2 * a) / R ^ 2 ≤ D * B (m * l) ^ 2 / B l ^ 2 := by
  have hl0 : 0 < l := by linarith [hR.1]
  have h1 : l ≤ 2 * m * l := by nlinarith
  have h2 : l ≤ m * l := by nlinarith
  have u := ratio_sq_up hR hl h1
  have d := ratio_sq_down hR hl h2
  rw [show 2 * m * l / l = 2 * m by field_simp] at u
  rw [show m * l / l = m by field_simp] at d
  constructor
  · calc D * B (2 * m * l) ^ 2 / B l ^ 2 = D * (B (2 * m * l) ^ 2 / B l ^ 2) := by ring
      _ ≤ D * (R ^ 2 * (2 * m) ^ (2 * b)) := mul_le_mul_of_nonneg_left u hD
      _ = _ := by ring
  · calc D * m ^ (2 * a) / R ^ 2 = D * (m ^ (2 * a) / R ^ 2) := by ring
      _ ≤ D * (B (m * l) ^ 2 / B l ^ 2) := mul_le_mul_of_nonneg_left d hD
      _ = _ := by ring

/-- The cost level of a stage: at T = (B/c)(m log max C 1 + s) the bound
C^m e^{-cT/B} of `cost_stage` is at most e^{-s}. -/
lemma cost_tail {B c C s : ℝ} (hB : 0 < B) (hc : 0 < c) (m : ℕ) :
    ENNReal.ofReal C ^ m * ENNReal.ofReal (exp (-(c / B *
        (B / c * (m * Real.log (max C 1) + s))))) ≤ ENNReal.ofReal (exp (-s)) := by
  have hCe : C ≤ exp (Real.log (max C 1)) := by
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))]; exact le_max_left _ _
  have e : c / B * (B / c * (m * Real.log (max C 1) + s)) = m * Real.log (max C 1) + s := by
    field_simp
  rw [e]
  calc ENNReal.ofReal C ^ m * ENNReal.ofReal (exp (-(m * Real.log (max C 1) + s)))
      ≤ ENNReal.ofReal (exp (Real.log (max C 1))) ^ m *
          ENNReal.ofReal (exp (-(m * Real.log (max C 1) + s))) := by gcongr
    _ = ENNReal.ofReal (exp (m * Real.log (max C 1) + -(m * Real.log (max C 1) + s))) := by
        rw [← ENNReal.ofReal_pow (exp_pos _).le, ← Real.exp_natCast_mul,
          ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    _ = ENNReal.ofReal (exp (-s)) := by congr 2; ring

/-- The number of steps of stage j: with k₁ = 1/(2a) there is C₁ ≥ 1 such that
m ≥ C₁ x^{k₁} gives κ m^{2a} ≥ 2x (x = u + j: stage failure ≤ e^{-2(u+j)}). -/
lemma stage_count {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ x m : ℝ, 0 ≤ x → C₁ * x ^ (2 * a)⁻¹ ≤ m → 2 * x ≤ κ * m ^ (2 * a) := by
  have h2a : 0 < 2 * a := by linarith
  refine ⟨max 1 ((2 / κ) ^ (2 * a)⁻¹), le_max_left _ _, fun x m hx hm => ?_⟩
  set C₁ := max 1 ((2 / κ) ^ (2 * a)⁻¹)
  have hC₁ : 0 ≤ C₁ := zero_le_one.trans (le_max_left _ _)
  have hC : 2 / κ ≤ C₁ ^ (2 * a) := by
    calc 2 / κ = ((2 / κ) ^ (2 * a)⁻¹) ^ (2 * a) :=
          (Real.rpow_inv_rpow (by positivity) h2a.ne').symm
      _ ≤ C₁ ^ (2 * a) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) h2a.le
  have hlow : C₁ ^ (2 * a) * x ≤ m ^ (2 * a) := by
    calc C₁ ^ (2 * a) * x = (C₁ * x ^ (2 * a)⁻¹) ^ (2 * a) := by
          rw [Real.mul_rpow hC₁ (Real.rpow_nonneg hx _), Real.rpow_inv_rpow hx h2a.ne']
      _ ≤ m ^ (2 * a) := Real.rpow_le_rpow (by positivity) hm h2a.le
  calc 2 * x = κ * (2 / κ * x) := by field_simp
    _ ≤ κ * (C₁ ^ (2 * a) * x) := by gcongr
    _ ≤ κ * m ^ (2 * a) := by gcongr

/-- The stage failures sum: Σ_{j<J} e^{-2(u+j)} ≤ 2 e^{-u} for u ≥ 0. -/
lemma geom_tail {u : ℝ} (hu : 0 ≤ u) (J : ℕ) :
    ∑ j ∈ Finset.range J, exp (-(2 * (u + j))) ≤ 2 * exp (-u) := by
  have hq0 : 0 ≤ exp (-2) := (exp_pos _).le
  have hq2 : exp (-2) ≤ 1 / 2 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (2 : ℝ)]
  have hq1 : exp (-2) < 1 := by linarith
  have e : ∀ j : ℕ, exp (-(2 * (u + j))) = exp (-(2 * u)) * exp (-2) ^ j := fun j => by
    rw [← Real.exp_natCast_mul, ← exp_add]; congr 1; ring
  simp_rw [e, ← Finset.mul_sum]
  calc exp (-(2 * u)) * ∑ j ∈ Finset.range J, exp (-2) ^ j
      ≤ exp (-(2 * u)) * (1 - exp (-2))⁻¹ := by
        gcongr
        rw [← tsum_geometric_of_lt_one hq0 hq1]
        exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _
          (fun j _ => pow_nonneg hq0 j)
    _ ≤ exp (-u) * 2 := by
        have i1 : exp (-(2 * u)) ≤ exp (-u) := exp_le_exp.mpr (by linarith)
        have i2 : (1 - exp (-2))⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        exact mul_le_mul i1 i2 (by positivity) (exp_pos _).le
    _ = 2 * exp (-u) := mul_comm _ _

/-- E:tt-R, the cost scale downwards: B(s) ≤ R B(t) (s/t)^a for t₀ ≤ s ≤ t. -/
lemma scale_down {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {s t : ℝ} (hs : t₀ ≤ s)
    (hst : s ≤ t) : B s ≤ R * B t * (s / t) ^ a := by
  obtain ⟨ht0, -, -, -, hR1, hpos, -, hrat⟩ := hR
  have q := (hrat s t hs hst).1
  have hs0 : 0 < s := by linarith
  have ht : 0 < t := by linarith
  have hBs := hpos s hs
  have hBt := hpos t (hs.trans hst)
  have hst' : (t / s) ^ a * (s / t) ^ a = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm, mul_comm t s,
      div_self (by positivity), Real.one_rpow]
  have hp : 0 < (s / t) ^ a := Real.rpow_pos_of_pos (by positivity) _
  rw [div_le_div_iff₀ (by linarith) hBs] at q
  calc B s = B s * ((t / s) ^ a * (s / t) ^ a) := by rw [hst', mul_one]
    _ = (t / s) ^ a * B s * (s / t) ^ a := by ring
    _ ≤ B t * R * (s / t) ^ a := by gcongr
    _ = R * B t * (s / t) ^ a := by ring

/-- Polynomial times geometric, uniformly in the shift: for 0 ≤ q < 1 and k ≥ 0 there
is S with Σ_{j<J} (u+j)^k q^j ≤ S u^k for every u ≥ 1 and J (the sum of stage costs). -/
lemma poly_geom_sum {q k : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hk : 0 ≤ k) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ u : ℝ, 1 ≤ u → ∀ J : ℕ,
      ∑ j ∈ Finset.range J, (u + j) ^ k * q ^ j ≤ S * u ^ k := by
  set n := ⌈k⌉₊
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  set f : ℕ → ℝ := fun j => 2 ^ n * (((j : ℝ) ^ n + 1) * q ^ j)
  have hf : Summable f := ((summable_pow_mul_geometric_of_norm_lt_one n hqn).add
    (summable_geometric_of_lt_one hq0 hq1) |>.congr (fun j => by ring)).mul_left _
  have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
  refine ⟨∑' j, f j, tsum_nonneg hf0, fun u hu J => ?_⟩
  have hu0 : 0 < u := by linarith
  have pt : ∀ j : ℕ, (u + j) ^ k * q ^ j ≤ u ^ k * f j := fun j => by
    have h1 : u + j ≤ u * (1 + j) := by nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have h2 : (1 + (j : ℝ)) ^ k ≤ (1 + (j : ℝ)) ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
        (Nat.le_ceil k)
    have h3 : (1 + (j : ℝ)) ^ n ≤ 2 ^ n * ((j : ℝ) ^ n + 1) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [Nat.cast_zero, add_zero, one_pow]
        rcases Nat.eq_zero_or_pos n with hn | hn
        · simp [hn]
        · rw [zero_pow hn.ne', zero_add, mul_one]; exact one_le_pow₀ (by norm_num)
      · have : 1 + (j : ℝ) ≤ 2 * j := by
          have : (1 : ℝ) ≤ j := by exact_mod_cast hj
          linarith
        calc (1 + (j : ℝ)) ^ n ≤ (2 * j) ^ n := pow_le_pow_left₀ (by positivity) this n
          _ = 2 ^ n * (j : ℝ) ^ n := mul_pow _ _ _
          _ ≤ 2 ^ n * ((j : ℝ) ^ n + 1) := by gcongr; linarith
    calc (u + j) ^ k * q ^ j ≤ (u * (1 + j)) ^ k * q ^ j := by
          gcongr
      _ = u ^ k * ((1 + j) ^ k * q ^ j) := by
          rw [Real.mul_rpow hu0.le (by positivity)]; ring
      _ ≤ u ^ k * ((1 + j) ^ n * q ^ j) := by gcongr
      _ ≤ u ^ k * f j := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (1 + (j : ℝ)) ^ n * q ^ j ≤ 2 ^ n * ((j : ℝ) ^ n + 1) * q ^ j :=
                mul_le_mul_of_nonneg_right h3 (pow_nonneg hq0 j)
            _ = f j := by simp only [f]; ring
  calc ∑ j ∈ Finset.range J, (u + j) ^ k * q ^ j ≤ ∑ j ∈ Finset.range J, u ^ k * f j :=
        Finset.sum_le_sum fun j _ => pt j
    _ = u ^ k * ∑ j ∈ Finset.range J, f j := (Finset.mul_sum _ _ _).symm
    _ ≤ u ^ k * ∑' j, f j := by
        gcongr
        exact hf.sum_le_tsum _ (fun j _ => hf0 j)
    _ = (∑' j, f j) * u ^ k := mul_comm _ _

end Scales

/-! ### Step 4 assembly: the step schedule -/

section Schedule

/-- K_j = Σ_{i<j} m_i: stage j occupies the steps K_j, …, K_j + m_j - 1. -/
def cumul (m : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, m i

lemma cumul_succ (m : ℕ → ℕ) (j : ℕ) : cumul m (j + 1) = cumul m j + m j :=
  Finset.sum_range_succ _ _

lemma cumul_mono (m : ℕ → ℕ) : Monotone (cumul m) :=
  monotone_nat_of_le_succ fun j => by rw [cumul_succ]; omega

lemma le_cumul {m : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j) (j : ℕ) : j ≤ cumul m j := by
  induction j with
  | zero => simp [cumul]
  | succ j ih => rw [cumul_succ]; have := hm j; omega

/-- The stage of step k (each stage has at least one step). -/
def stageOf {m : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j) (k : ℕ) : ℕ :=
  Nat.find (⟨k, (le_cumul hm (k + 1)).trans_lt' (Nat.lt_succ_self k)⟩ :
    ∃ j, k < cumul m (j + 1))

lemma stageOf_eq {m : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j) {j i : ℕ} (hi : i < m j) :
    stageOf hm (cumul m j + i) = j := by
  rw [stageOf, Nat.find_eq_iff]
  refine ⟨by rw [cumul_succ]; omega, fun n hn => ?_⟩
  have := cumul_mono m (show n + 1 ≤ j by omega)
  omega

/-- Top-down cuts: step k covers (g k, g k + L k] with g k = top - Σ_{i ≤ k} L i. -/
def cut (top : Time) (L : ℕ → Time) (k : ℕ) : Time := top - ∑ i ∈ Finset.range (k + 1), L i

lemma tile_nnreal {T a b c : NNReal} (h : a + c ≤ T) (hb : b ≤ a) : T - (a + c) + c ≤ T - b := by
  have hb' : b ≤ T := hb.trans (le_self_add.trans h)
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_sub h, NNReal.coe_sub hb', NNReal.coe_add]
  have := NNReal.coe_le_coe.mpr hb
  linarith

/-- The tiling hypothesis of `follow_stage`, `stage_fail` and `cost_stage`: the
interval of step k lies below every earlier cut, while the steps fit under top. -/
lemma cut_tile {top : Time} {L : ℕ → Time} {k : ℕ}
    (hk : ∑ i ∈ Finset.range (k + 1), L i ≤ top) :
    ∀ j < k, cut top L k + L k ≤ cut top L j := by
  intro j hj
  have hS : ∑ i ∈ Finset.range (j + 1), L i ≤ ∑ i ∈ Finset.range k, L i :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  rw [Finset.sum_range_succ L k] at hk
  unfold cut
  rw [Finset.sum_range_succ L k]
  exact tile_nnreal hk hS

/-- A sum over the steps of the first J stages, of a function of the stage. -/
lemma sum_stages {m : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j) (f : ℕ → ℝ) (J : ℕ) :
    ∑ i ∈ Finset.range (cumul m J), f (stageOf hm i) = ∑ j ∈ Finset.range J, m j * f j := by
  induction J with
  | zero => simp [cumul]
  | succ J ih =>
    rw [cumul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ _ J]
    congr 1
    rw [Finset.sum_congr rfl fun i hi => by rw [stageOf_eq hm (Finset.mem_range.mp hi)]]
    simp

/-- Stage j: length h_j = t/2^j, m_j = ⌈C₁(u+j)^{k₁}⌉₊ steps of length l_j = h_j/(2m_j). -/
def stageLen (t : ℝ) (j : ℕ) : ℝ := t / 2 ^ j

def stageCount (C₁ k₁ u : ℝ) (j : ℕ) : ℕ := ⌈C₁ * (u + j) ^ k₁⌉₊

def stepLen (t C₁ k₁ u : ℝ) (j : ℕ) : ℝ := stageLen t j / (2 * stageCount C₁ k₁ u j)

lemma stageCount_pos {C₁ k₁ u : ℝ} (hC₁ : 1 ≤ C₁) (hk₁ : 0 ≤ k₁) (hu : 1 ≤ u) (j : ℕ) :
    1 ≤ stageCount C₁ k₁ u j := by
  have h1 : 1 ≤ (u + j) ^ k₁ :=
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) hk₁
  have : (0 : ℝ) < C₁ * (u + j) ^ k₁ := by nlinarith
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'

/-- A stage's steps fill half of it: m_j l_j = h_j/2. -/
lemma stage_fill {C₁ k₁ u : ℝ} (hC₁ : 1 ≤ C₁) (hk₁ : 0 ≤ k₁) (hu : 1 ≤ u) (t : ℝ) (j : ℕ) :
    stageCount C₁ k₁ u j * stepLen t C₁ k₁ u j = stageLen t j / 2 := by
  have : (0 : ℝ) < stageCount C₁ k₁ u j := by exact_mod_cast stageCount_pos hC₁ hk₁ hu j
  simp only [stepLen]
  field_simp

/-- The first J stages use t − h_J of the time. -/
lemma stages_used (t : ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range J, stageLen t j / 2 = t - stageLen t J := by
  induction J with
  | zero => simp [stageLen]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [stageLen, pow_succ]
    field_simp
    ring

/-- Some stage has steps shorter than t* > 0: the last stage J is well defined. -/
lemma stage_ends {C₁ k₁ u t ts : ℝ} (hC₁ : 1 ≤ C₁) (hk₁ : 0 ≤ k₁) (hu : 1 ≤ u) (ht : 0 ≤ t)
    (hts : 0 < ts) : ∃ j, stepLen t C₁ k₁ u j < ts := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / ts) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  have hm : (1 : ℝ) ≤ 2 * stageCount C₁ k₁ u n := by
    have : (1 : ℝ) ≤ stageCount C₁ k₁ u n := by exact_mod_cast stageCount_pos hC₁ hk₁ hu n
    linarith
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  calc stepLen t C₁ k₁ u n ≤ stageLen t n :=
        div_le_self (div_nonneg ht hp.le) hm
    _ < ts := by
        simp only [stageLen]
        rw [div_lt_iff₀ hp]
        rw [div_lt_iff₀ hts] at hn
        linarith

/-- The union over stages. D j and S j are the distance and the cost at the start of
stage j; stage j fails if it starts within R j and ends beyond R (j+1) (probability
≤ ε j), or costs at least T j (probability ≤ δ j). Off these events the walk ends
within R J at total cost ≤ Σ T j. Subadditivity of the outer measure only: no
measurability is used (point 3). -/
lemma stages_union {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D S : ℕ → Ω → ℝ)
    (R T : ℕ → ℝ) (ε δ : ℕ → ℝ≥0∞) (J : ℕ)
    (hA : ∀ j < J, P {ω | D j ω ≤ R j ∧ R (j + 1) ≤ D (j + 1) ω} ≤ ε j)
    (hB : ∀ j < J, P {ω | T j ≤ S (j + 1) ω - S j ω} ≤ δ j) :
    P {ω | D 0 ω ≤ R 0 ∧ ¬ (D J ω ≤ R J ∧ S J ω - S 0 ω ≤ ∑ j ∈ Finset.range J, T j)} ≤
      ∑ j ∈ Finset.range J, (ε j + δ j) := by
  set A := fun j => {ω | D j ω ≤ R j ∧ R (j + 1) ≤ D (j + 1) ω}
  set B := fun j => {ω | T j ≤ S (j + 1) ω - S j ω}
  have sub : {ω | D 0 ω ≤ R 0 ∧ ¬ (D J ω ≤ R J ∧ S J ω - S 0 ω ≤ ∑ j ∈ Finset.range J, T j)} ⊆
      ⋃ j ∈ Finset.range J, (A j ∪ B j) := by
    rintro ω ⟨h0, hbad⟩
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range, not_exists,
      not_or] at hno
    have key : ∀ n ≤ J, D n ω ≤ R n ∧ S n ω - S 0 ω ≤ ∑ j ∈ Finset.range n, T j := by
      intro n
      induction n with
      | zero => intro _; simp [h0]
      | succ n ih =>
        intro hn
        obtain ⟨hD, hS⟩ := ih (by omega)
        obtain ⟨hA', hB'⟩ := hno n (by omega)
        have hD' : ¬ R (n + 1) ≤ D (n + 1) ω := fun h => hA' ⟨hD, h⟩
        have hS' : ¬ T n ≤ S (n + 1) ω - S n ω := hB'
        refine ⟨(not_le.mp hD').le, ?_⟩
        rw [Finset.sum_range_succ]
        linarith [not_le.mp hS']
    exact hbad (key J le_rfl)
  calc P {ω | D 0 ω ≤ R 0 ∧ ¬ (D J ω ≤ R J ∧ S J ω - S 0 ω ≤ ∑ j ∈ Finset.range J, T j)}
      ≤ P (⋃ j ∈ Finset.range J, (A j ∪ B j)) := measure_mono sub
    _ ≤ ∑ j ∈ Finset.range J, P (A j ∪ B j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range J, (P (A j) + P (B j)) :=
        Finset.sum_le_sum fun j _ => measure_union_le _ _
    _ ≤ ∑ j ∈ Finset.range J, (ε j + δ j) := Finset.sum_le_sum fun j hj =>
        add_le_add (hA j (Finset.mem_range.mp hj)) (hB j (Finset.mem_range.mp hj))

/-- The last stage J: every earlier stage has steps of length ≥ t*, stage J does not,
and so h_J < 2 m_J t*. -/
lemma last_stage {C₁ k₁ u t ts : ℝ} (hC₁ : 1 ≤ C₁) (hk₁ : 0 ≤ k₁) (hu : 1 ≤ u) (ht : 0 ≤ t)
    (hts : 0 < ts) : ∃ J : ℕ, (∀ j < J, ts ≤ stepLen t C₁ k₁ u j) ∧
      stepLen t C₁ k₁ u J < ts ∧ stageLen t J < 2 * stageCount C₁ k₁ u J * ts := by
  classical
  have hex := stage_ends hC₁ hk₁ hu ht hts
  refine ⟨Nat.find hex, fun j hj => not_lt.mp (Nat.find_min hex hj), Nat.find_spec hex, ?_⟩
  have hf := stage_fill hC₁ hk₁ hu t (Nat.find hex)
  have hm : (0 : ℝ) < stageCount C₁ k₁ u (Nat.find hex) := by
    exact_mod_cast stageCount_pos hC₁ hk₁ hu _
  have := Nat.find_spec hex
  nlinarith

/-- The cost levels of the stages sum to O(B(t) u^{k₁}): T_j = (B(l_j)/c)(m_j log max C 1
+ 2(u+j)) with u + j ≤ m_j ≤ 2C₁(u+j)^{k₁} (k₁ ≥ 1), B(l_j) ≤ R B(t) (2^{-a})^j
(`scale_down`) and `poly_geom_sum`. K₂ comes before u, t and J. -/
lemma stages_cost {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C C₁ k₁ : ℝ}
    (hc : 0 < c) (hC₁ : 1 ≤ C₁) (hk₁ : 1 ≤ k₁) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ (u t ts : ℝ) (J : ℕ), 1 ≤ u → t₀ ≤ t → t₀ ≤ ts →
      (∀ j < J, ts ≤ stepLen t C₁ k₁ u j) →
      ∑ j ∈ Finset.range J, B (stepLen t C₁ k₁ u j) / c *
          (stageCount C₁ k₁ u j * Real.log (max C 1) + 2 * (u + j)) ≤ K₂ * B t * u ^ k₁ := by
  have ha : 0 < a := hR.2.1
  have hR1 : 1 ≤ R := hR.2.2.2.2.1
  set q : ℝ := (1 / 2) ^ a
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  obtain ⟨S, hS0, hS⟩ := poly_geom_sum hq0 hq1 (by linarith : 0 ≤ k₁)
  set L := Real.log (max C 1)
  have hL : 0 ≤ L := Real.log_nonneg (le_max_right _ _)
  set K' := 2 * R * C₁ * (L + 2) / c
  have hK' : 0 ≤ K' := by positivity
  refine ⟨K' * S, mul_nonneg hK' hS0, fun u t ts J hu htt hts hJ => ?_⟩
  have ht : 0 ≤ t := by linarith [hR.1]
  have hBt : 0 < B t := hR.2.2.2.2.2.1 t htt
  have term : ∀ j < J, B (stepLen t C₁ k₁ u j) / c *
      (stageCount C₁ k₁ u j * L + 2 * (u + j)) ≤ K' * B t * ((u + j) ^ k₁ * q ^ j) := by
    intro j hj
    set l := stepLen t C₁ k₁ u j
    set mj : ℝ := ((stageCount C₁ k₁ u j : ℕ) : ℝ)
    set x : ℝ := u + j
    have hx : 1 ≤ x := by simp only [x]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have hmj1 : 1 ≤ mj := by
      simp only [mj]; exact_mod_cast stageCount_pos (k₁ := k₁) hC₁ (by linarith) hu j
    have hl : t₀ ≤ l := hts.trans (hJ j hj)
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hlt : l ≤ t := by
      simp only [l, stepLen, stageLen]
      calc t / 2 ^ j / (2 * mj) ≤ t / 2 ^ j := div_le_self (by positivity) (by linarith)
        _ ≤ t := div_le_self ht (one_le_pow₀ (by norm_num))
    have hBl0 : 0 < B l := hR.2.2.2.2.2.1 l hl
    have ht0 : 0 < t := by linarith [hR.1]
    have hratio : l / t ≤ (1 / 2) ^ j := by
      simp only [l, stepLen, stageLen]
      rw [div_le_iff₀ ht0]
      calc t / 2 ^ j / (2 * mj) ≤ t / 2 ^ j := div_le_self (by positivity) (by linarith)
        _ = (1 / 2) ^ j * t := by rw [one_div_pow]; ring
    have hBl : B l ≤ R * B t * q ^ j := by
      calc B l ≤ R * B t * (l / t) ^ a := scale_down hR hl hlt
        _ ≤ R * B t * ((1 / 2) ^ j) ^ a := by
            gcongr
            exact div_nonneg (by linarith [hR.1]) ht0.le
        _ = R * B t * q ^ j := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hxk : x ≤ x ^ k₁ := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ k₁ := Real.rpow_le_rpow_of_exponent_le hx hk₁
    have hxk1 : 1 ≤ x ^ k₁ := Real.one_le_rpow hx (by linarith)
    have hceil : C₁ * x ^ k₁ ≤ mj := Nat.le_ceil _
    have hmj : mj ≤ 2 * C₁ * x ^ k₁ := by
      have := Nat.ceil_lt_add_one (show 0 ≤ C₁ * x ^ k₁ by positivity)
      have h1 : 1 ≤ C₁ * x ^ k₁ := by nlinarith
      simp only [mj, stageCount]
      linarith
    have hxm : x ≤ mj := by nlinarith
    calc B l / c * (mj * L + 2 * x) ≤ B l / c * (mj * (L + 2)) := by
          gcongr; nlinarith
      _ ≤ (R * B t * q ^ j) / c * ((2 * C₁ * x ^ k₁) * (L + 2)) := by
          gcongr
      _ = K' * B t * (x ^ k₁ * q ^ j) := by simp only [K']; ring
  calc ∑ j ∈ Finset.range J, B (stepLen t C₁ k₁ u j) / c *
        (stageCount C₁ k₁ u j * L + 2 * (u + j))
      ≤ ∑ j ∈ Finset.range J, K' * B t * ((u + j) ^ k₁ * q ^ j) :=
        Finset.sum_le_sum fun j hj => term j (Finset.mem_range.mp hj)
    _ = K' * B t * ∑ j ∈ Finset.range J, (u + j) ^ k₁ * q ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ K' * B t * (S * u ^ k₁) := by gcongr; exact hS u hu J
    _ = K' * S * B t * u ^ k₁ := by ring

end Schedule

/-! ### Step 4: the staged walk on the schedule -/

section StagedWalk

open Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The walk of the schedule: stage j has m j steps of length l j with selector F j and
cost level Lv j, top-down cuts `cut`, constant target yv. Per stage, `stage_fail` bounds
the failure (ε j) and `cost_stage` the overspend (δ j) on measurable walk events;
`stages_union` adds them up (outer-measure subadditivity, the only point 3 step). -/
lemma stages_walk (h : MarkedClocks α P N M) {m : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j) (J : ℕ)
    (F : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ) (hF : ∀ j τ, Measurable (F j τ)) (l : ℕ → Time)
    (hcut : ∀ j τ x x' θ, atCut (l j) x = atCut (l j) x' → F j τ (x, θ) = F j τ (x', θ))
    (Lv : ℕ → ℝ) (top : Time) (yv : ℝ) (x₀ : ℤ)
    (hfit : ∑ i ∈ Finset.range (cumul m J), l (stageOf hm i) ≤ top)
    {U : ℕ → Ω → ℝ} (hUm : ∀ k, Measurable (U k)) (hUi : iIndepFun U P)
    (hXU : IndepFun (fun ω => (N ω, M ω)) (fun ω k => U k ω) P)
    {c C lam : ℝ} (hc : 0 < c) (hl : 0 < lam) (hlk : lam ≤ c / 2)
    (hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)))
    (W : ℕ → ℝ) (hW : ∀ j < J, 0 < W j)
    (hD : ∀ j < J, ∀ k τ, Integrable (fun ω => ((F j τ (record N M ω, U k ω)).1 : ℝ)) P ∧
      c * W j ≤ (if τ then (1:ℝ) else -1) * ∫ ω, ((F j τ (record N M ω, U k ω)).1 : ℝ) ∂P ∧
      Integrable (fun ω => exp (c * (|((F j τ (record N M ω, U k ω)).1 : ℝ)| / W j))) P ∧
      ∫ ω, exp (c * (|((F j τ (record N M ω, U k ω)).1 : ℝ)| / W j)) ∂P ≤ C)
    (Rr : ℕ → ℝ) (hRm : ∀ j < J, Rr j / W j ≤ c * m j / 4)
    (b T : ℕ → ℝ) (hb : ∀ j < J, 0 < b j) (Cc : ℝ)
    (hC : ∀ j < J, ∀ k τ, Integrable (fun ω => exp (b j * max 0 (Lv j -
        ((F j τ (record N M ω, U k ω)).2 : ℝ)))) P ∧
      ∫ ω, exp (b j * max 0 (Lv j - ((F j τ (record N M ω, U k ω)).2 : ℝ))) ∂P ≤ Cc) :
    P {ω | |yv - (walkG (fun k => F (stageOf hm k)) (fun _ => yv) x₀ (fun k => Lv (stageOf hm k))
          (cut top fun k => l (stageOf hm k)) (cumul m 0) (record N M ω, fun i => U i ω)).1| ≤ Rr 0 ∧
        ¬ (|yv - (walkG (fun k => F (stageOf hm k)) (fun _ => yv) x₀ (fun k => Lv (stageOf hm k))
          (cut top fun k => l (stageOf hm k)) (cumul m J) (record N M ω, fun i => U i ω)).1| ≤ Rr J ∧
          (walkG (fun k => F (stageOf hm k)) (fun _ => yv) x₀ (fun k => Lv (stageOf hm k))
            (cut top fun k => l (stageOf hm k)) (cumul m J) (record N M ω, fun i => U i ω)).2 -
          (walkG (fun k => F (stageOf hm k)) (fun _ => yv) x₀ (fun k => Lv (stageOf hm k))
            (cut top fun k => l (stageOf hm k)) (cumul m 0) (record N M ω, fun i => U i ω)).2 ≤
            ∑ j ∈ Finset.range J, T j)} ≤
      ∑ j ∈ Finset.range J,
        ((1 + ENNReal.ofReal (exp (c ^ 2 / 2) * C) * (1 - ENNReal.ofReal (1 - c * lam / 4))⁻¹) *
            ENNReal.ofReal (exp (-(lam * (Rr (j + 1) / W j)))) +
          ENNReal.ofReal Cc ^ m j * ENNReal.ofReal (exp (-(b j * T j)))) := by
  set Fs : ℕ → Bool → Catalogue × ℝ → ℤ × ℤ := fun k => F (stageOf hm k) with hFs_def
  set ls : ℕ → Time := fun k => l (stageOf hm k) with hls_def
  set Ls : ℕ → ℝ := fun k => Lv (stageOf hm k) with hLs_def
  set g := cut top ls
  set X := fun j ω => walkG Fs (fun _ => yv) x₀ Ls g (cumul m j) (record N M ω, fun i => U i ω)
  have hFs : ∀ k τ, Measurable (Fs k τ) := fun k τ => hF _ τ
  have hcutS : ∀ k τ x x' θ, atCut (ls k) x = atCut (ls k) x' → Fs k τ (x, θ) = Fs k τ (x', θ) :=
    fun k => hcut (stageOf hm k)
  have tile : ∀ j < J, ∀ i < m j, ∀ j' < cumul m j + i,
      g (cumul m j + i) + ls (cumul m j + i) ≤ g j' := by
    intro j hj i hi j' hj'
    refine cut_tile (le_trans (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr ?_)) hfit)
      j' hj'
    have := cumul_mono m (show j + 1 ≤ J by omega)
    rw [cumul_succ] at this
    omega
  refine stages_union P (fun j ω => |yv - ((X j ω).1 : ℝ)|) (fun j ω => (X j ω).2) Rr T _ _ J
    (fun j hj => ?_) (fun j hj => ?_)
  · have Sf := stage_fail (x₀ := x₀) (Ls := Ls) (y := fun _ => yv) h hFs hcutS hUm hUi hXU
      (k₀ := cumul m j) (m := m j) (tile j hj) (hW j hj) hc
      (fun i hi τ => by simpa only [Fs, stageOf_eq hm hi] using hD j hj (cumul m j + i) τ)
      (fun i _ => by simp only [sub_self, abs_zero]; exact (div_pos (mul_pos hc (hW j hj)) two_pos).le)
      hl hlk hlc (hRm j hj) (Rr (j + 1))
    simp only [X]
    rw [cumul_succ]
    exact Sf
  · have Sc := cost_stage (y := fun _ => yv) (x₀ := x₀) (Ls := Ls) h hFs hcutS hUm hUi hXU
      (k₀ := cumul m j) (m := m j) (tile j hj) (hb j hj)
      (fun i hi τ => by simpa only [Fs, Ls, stageOf_eq hm hi] using hC j hj (cumul m j + i) τ) (T j)
    simp only [X]
    rw [cumul_succ]
    exact Sc

end StagedWalk

/-! ### Selectors from Directions, with the route clause -/

section Selectors

universe w

/-- A family of Directions selectors with constants c, C, t₁: for every duration
t ≥ t₁ the selector F t has all clauses of `Directions` at t, the route clause
included (the body of `Directions` after its ∃ F). -/
def Selector.{w'} (α : unitInterval) (v : ℝ) (B : ℝ → ℝ) (c C t₁ : ℝ)
    (F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ) : Prop :=
  ∀ t : Time, t₁ ≤ (t : ℝ) →
    (∀ τ, Measurable (F t τ)) ∧
    (∀ τ x x' θ, Cell.atCut t x = Cell.atCut t x' → F t τ (x, θ) = F t τ (x', θ)) ∧
    ∀ (Ω : Type w') [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Cell.Bits) (U : Ω → ℝ),
      MarkedClocks α P N M → HasLaw U (volume.restrict (Icc (0:ℝ) 1)) P →
      IndepFun (fun ω => (N ω, M ω)) U P →
      let Z := fun τ ω => (F t τ ((N ω, Cell.marks (M ω)), U ω)).1
      let Q := fun τ ω => (F t τ ((N ω, Cell.marks (M ω)), U ω)).2
      (∀ᵐ ω ∂P, ∀ τ, Q τ ω ∈ Cell.weightsAt (N ω) (Cell.marks (M ω)) 0 t (Z τ ω) 0) ∧
      ∀ τ : Bool, Integrable (fun ω => (Z τ ω : ℝ)) P ∧
        c * B t ^ 2 ≤ (if τ then 1 else -1) * ∫ ω, (Z τ ω : ℝ) ∂P ∧
        let E := fun ω => Real.exp (c * (|(Z τ ω : ℝ)| / B t ^ 2 +
          max 0 ((t : ℝ) * v - Q τ ω) / B t))
        Integrable E P ∧ ∫ ω, E ω ∂P ≤ C

/-- `Directions` gives a selector family: one choice of F for every duration t ≥ t₁. -/
lemma directions_selector {α : unitInterval} {v : ℝ} {B : ℝ → ℝ} (hd : Directions.{w} α v B) :
    ∃ c C t₁ : ℝ, ∃ F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ,
      0 < c ∧ 0 < C ∧ Selector.{w} α v B c C t₁ F := by
  obtain ⟨c, C, t₁, hc, hC, hall⟩ := hd
  choose! F hF using hall
  exact ⟨c, C, t₁, F, hc, hC, hF⟩

/-- The moments of a selector at a duration l ≥ t₁ on Ω × coins (as in
`follow_directions`): the displacement in units B(l)² and the cost at rate c/B(l). -/
lemma selector_moments {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {c C t₁ : ℝ} {F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ}
    (hS : Selector.{w} α v B c C t₁ F) {l : Time} (hl : t₁ ≤ (l : ℝ)) (hB : 0 < B l)
    (hc : 0 ≤ c) (k : ℕ) (τ : Bool) :
    (Integrable (fun q : Ω × (ℕ → ℝ) => ((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1)
        (fun q => M q.1) q, q.2 k)).1 : ℝ)) (P.prod coins) ∧
      c * B l ^ 2 ≤ (if τ then (1:ℝ) else -1) * ∫ q, ((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1)
        (fun q => M q.1) q, q.2 k)).1 : ℝ) ∂(P.prod coins) ∧
      Integrable (fun q : Ω × (ℕ → ℝ) => exp (c * (|((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1)
        (fun q => M q.1) q, q.2 k)).1 : ℝ)| / B l ^ 2))) (P.prod coins) ∧
      ∫ q, exp (c * (|((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1)
        (fun q => M q.1) q, q.2 k)).1 : ℝ)| / B l ^ 2)) ∂(P.prod coins) ≤ C) ∧
    (Integrable (fun q : Ω × (ℕ → ℝ) => exp (c / B l * max 0 ((l : ℝ) * v -
        ((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, q.2 k)).2 : ℝ))))
        (P.prod coins) ∧
      ∫ q, exp (c / B l * max 0 ((l : ℝ) * v -
        ((F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, q.2 k)).2 : ℝ)))
        ∂(P.prod coins) ≤ C) := by
  obtain ⟨hM, hUm, hUi, hUl, hXU⟩ := coin_space (P := P) h
  obtain ⟨hFm, -, hsp⟩ := hS l hl
  have hW : 0 < B l ^ 2 := by positivity
  have mo : Measurable fun q : Ω × (ℕ → ℝ) =>
      F l τ (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, q.2 k) :=
    (hFm τ).comp ((record_meas hM).prodMk (hUm k))
  have dk := hsp (Ω × (ℕ → ℝ)) (P.prod coins) (fun q => N q.1) (fun q => M q.1)
    (fun q => q.2 k) hM (hUl k) (hXU.comp measurable_id (measurable_pi_apply k))
  have mom := dir_moments (P := P.prod coins) (W := B l ^ 2) (Bt := B l)
    (L := (l : ℝ) * v) hW hB hc
    ((measurable_of_countable fun o : ℤ × ℤ => (o.1 : ℝ)).comp mo).aestronglyMeasurable
    ((measurable_of_countable fun o : ℤ × ℤ => (o.2 : ℝ)).comp mo).aestronglyMeasurable
    (dk.2 τ).2.2.1 (dk.2 τ).2.2.2
  exact ⟨⟨(dk.2 τ).1, (dk.2 τ).2.1, mom.1⟩, mom.2⟩

/-- A selector made total: F l for l ≥ t₁, a constant below (measurable, reads no data). -/
def guardSel (F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ) (t₁ : ℝ) (l : Time) :
    Bool → Cell.Catalogue × ℝ → ℤ × ℤ :=
  if t₁ ≤ (l : ℝ) then F l else fun _ _ => (0, 0)

/-- The walk of the schedule: stage j uses the selector Fj j and steps of length l j,
level l j · v, top-down cuts from top, constant target yv. -/
def stagedWalk (Fj : ℕ → Bool → Cell.Catalogue × ℝ → ℤ × ℤ) {m : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j)
    (l : ℕ → Time) (v : ℝ) (top : Time) (yv : ℝ) (x₀ : ℤ) :
    ℕ → Cell.Catalogue × (ℕ → ℝ) → ℤ × ℝ :=
  walkG (fun k => Fj (stageOf hm k)) (fun _ => yv) x₀ (fun k => (l (stageOf hm k) : ℝ) * v)
    (cut top fun k => l (stageOf hm k))

/-- J2 step 4. With a Selector family and E:tt-R, the staged walk from x (|x − y| ≤ D B(t)²) toward
y is within D B(h_J)² of y after the stages before J, at cost ≤ K₂ B(t) u^{k₁} (k₁ = 1/(2a)),
except with probability ≤ Cst e^{-u} on Ω × coins. C₁, K₂, Cst come before u, t, the sites and the
space's data (G1). -/
lemma stages_bound {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} (h : MarkedClocks α P N M)
    {v : ℝ} {B : ℝ → ℝ} {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c C t₁ : ℝ}
    {F : Time → Bool → Cell.Catalogue × ℝ → ℤ × ℤ} (hc : 0 < c) (hC : 0 < C)
    (hS : Selector.{w} α v B c C t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C₁ K₂ Cst : ℝ, 1 ≤ C₁ ∧ 0 ≤ K₂ ∧ 0 ≤ Cst ∧
      ∀ (u t : ℝ) (top : Time) (J : ℕ) (x y : ℤ) (hm : ∀ j, 1 ≤ stageCount C₁ (2 * a)⁻¹ u j),
        1 ≤ u → t₀ ≤ t → t ≤ (top : ℝ) →
        (∀ j < J, max t₀ t₁ ≤ stepLen t C₁ (2 * a)⁻¹ u j) → |(y : ℝ) - x| ≤ D * B t ^ 2 →
        (P.prod coins) {q | ¬ (|(y : ℝ) - (stagedWalk
            (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
            (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
            (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
            (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).1| ≤
              D * B (stageLen t J) ^ 2 ∧
            (stagedWalk (fun j => guardSel F t₁ (Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j))) hm
              (fun j => Real.toNNReal (stepLen t C₁ (2 * a)⁻¹ u j)) v top y x
              (cumul (stageCount C₁ (2 * a)⁻¹ u) J)
              (record (fun q : Ω × (ℕ → ℝ) => N q.1) (fun q => M q.1) q, fun i => q.2 i)).2 ≤
              K₂ * B t * u ^ (2 * a)⁻¹)} ≤
          ENNReal.ofReal (Cst * exp (-u)) := by
  have ht0 : 1 ≤ t₀ := hR.1
  have ha : 0 < a := hR.2.1
  have hb2 : b < 1 / 2 := hR.2.2.2.1
  have hab : a < b := hR.2.2.1
  have hR1 : 1 ≤ R := hR.2.2.2.2.1
  set k₁ : ℝ := (2 * a)⁻¹ with hk₁_def
  have hk₁ : 1 ≤ k₁ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  set lam : ℝ := min (c / 2) (c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)))
  have hl : 0 < lam := lt_min (by linarith) (by positivity)
  have hlk : lam ≤ c / 2 := min_le_left _ _
  have hlc : lam ≤ c * c ^ 2 / (64 * (exp (c ^ 2 / 2) * C)) := min_le_right _ _
  set ρ : ℝ≥0∞ := ENNReal.ofReal (1 - c * lam / 4)
  have hρ : ρ < 1 := by
    simp only [ρ]
    rw [ENNReal.ofReal_lt_one]
    nlinarith
  set K' : ℝ≥0∞ := ENNReal.ofReal (exp (c ^ 2 / 2) * C) * (1 - ρ)⁻¹
  have hK'fin : K' ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne')
  obtain ⟨m₀, hm₀1, hm₀⟩ := stage_rate (A := D * R ^ 2) (by positivity) hc hb2
  obtain ⟨C₁', hC₁'1, hC₁'⟩ := stage_count (κ := lam * D / R ^ 2) ha (by positivity)
  set C₁ := max C₁' m₀
  have hC₁ : 1 ≤ C₁ := hC₁'1.trans (le_max_left _ _)
  obtain ⟨K₂, hK₂0, hK₂⟩ := stages_cost (C := C) hR hc hC₁ hk₁
  refine ⟨C₁, K₂, (2 + K'.toReal) * 2, hC₁, hK₂0, by positivity, ?_⟩
  intro u t top J x y hm hu ht htop hJ hxy
  obtain ⟨hM, hUm, hUi, hUl, hXU⟩ := coin_space (P := P) h
  set m := stageCount C₁ k₁ u with hm_def
  set l : ℕ → Time := fun j => Real.toNNReal (stepLen t C₁ k₁ u j) with hl_def
  set Fj := fun j => guardSel F t₁ (l j) with hFj_def
  have hts : ∀ j < J, t₀ ≤ stepLen t C₁ k₁ u j := fun j hj => (le_max_left _ _).trans (hJ j hj)
  have hlj : ∀ j < J, ((l j : Time) : ℝ) = stepLen t C₁ k₁ u j := fun j hj =>
    Real.coe_toNNReal _ (by linarith [hts j hj])
  have hlt₀ : ∀ j < J, t₀ ≤ ((l j : Time) : ℝ) := fun j hj => by rw [hlj j hj]; exact hts j hj
  have hlt₁ : ∀ j < J, t₁ ≤ ((l j : Time) : ℝ) := fun j hj => by
    rw [hlj j hj]; exact (le_max_right _ _).trans (hJ j hj)
  have hBl : ∀ j < J, 0 < B (l j) := fun j hj => hR.2.2.2.2.2.1 _ (hlt₀ j hj)
  have hFj : ∀ j < J, Fj j = F (l j) := fun j hj => by simp [Fj, guardSel, hlt₁ j hj]
  have hFm : ∀ j τ, Measurable (Fj j τ) := by
    intro j τ
    simp only [Fj, guardSel]
    split_ifs with h'
    · exact (hS _ h').1 τ
    · exact measurable_const
  have hFc : ∀ j τ x x' θ, Cell.atCut (l j) x = Cell.atCut (l j) x' →
      Fj j τ (x, θ) = Fj j τ (x', θ) := by
    intro j τ x x' θ e
    simp only [Fj, guardSel]
    split_ifs with h'
    · exact (hS _ h').2.1 τ x x' θ e
    · rfl
  have hk0 : (0 : ℝ) ≤ k₁ := by linarith
  have hmR : ∀ j, (1 : ℝ) ≤ m j := fun j => by exact_mod_cast stageCount_pos hC₁ hk0 hu j
  have hmC : ∀ j, C₁ * (u + j) ^ k₁ ≤ m j := fun j => Nat.le_ceil _
  have hx1 : ∀ j : ℕ, (1 : ℝ) ≤ (u + j) ^ k₁ := fun j =>
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) hk0
  have hfill : ∀ j < J, 2 * (m j : ℝ) * ((l j : Time) : ℝ) = stageLen t j := fun j hj => by
    rw [hlj j hj]; linarith [stage_fill hC₁ hk0 hu t j]
  have hnext : ∀ j < J, (m j : ℝ) * ((l j : Time) : ℝ) = stageLen t (j + 1) := fun j hj => by
    rw [hlj j hj, stage_fill hC₁ hk0 hu t j]; simp only [stageLen, pow_succ]; ring
  -- the moments of each stage's selector
  have mom := fun j (hj : j < J) k τ =>
    selector_moments h hS (hlt₁ j hj) (hBl j hj) hc.le k τ
  have hfit : ∑ i ∈ Finset.range (cumul m J), l (stageOf hm i) ≤ top := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, sum_stages hm (fun j => ((l j : Time) : ℝ)) J]
    have e : ∑ j ∈ Finset.range J, (m j : ℝ) * ((l j : Time) : ℝ) =
        ∑ j ∈ Finset.range J, stageLen t j / 2 :=
      Finset.sum_congr rfl fun j hj => by linarith [hfill j (Finset.mem_range.mp hj)]
    rw [e, stages_used]
    have : 0 ≤ stageLen t J := div_nonneg (by linarith) (by positivity)
    linarith
  have hRm : ∀ j < J, D * B (stageLen t j) ^ 2 / B (l j) ^ 2 ≤ c * m j / 4 := fun j hj => by
    have sc := (stage_scales hR (hlt₀ j hj) (hmR j) (by linarith : (0:ℝ) ≤ D)).1
    rw [hfill j hj] at sc
    refine sc.trans (hm₀ _ ?_)
    calc m₀ ≤ C₁ := le_max_right _ _
      _ ≤ C₁ * (u + j) ^ k₁ := le_mul_of_one_le_right (by linarith) (hx1 j)
      _ ≤ m j := hmC j
  have hfail : ∀ j < J, 2 * (u + j) ≤ lam * (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2) :=
    fun j hj => by
    have sc := (stage_scales hR (hlt₀ j hj) (hmR j) (by linarith : (0:ℝ) ≤ D)).2
    rw [hnext j hj] at sc
    have hcount := hC₁' (u + j) (m j) (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
      (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) _)) (hmC j))
    calc 2 * (u + j) ≤ lam * D / R ^ 2 * (m j : ℝ) ^ (2 * a) := hcount
      _ = lam * (D * (m j : ℝ) ^ (2 * a) / R ^ 2) := by ring
      _ ≤ lam * (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2) := by gcongr
  have SW := stages_walk hM hm J Fj hFm l hFc (fun j => ((l j : Time) : ℝ) * v) top y x hfit
    hUm hUi hXU hc hl hlk hlc (fun j => B (l j) ^ 2) (fun j hj => pow_pos (hBl j hj) 2)
    (fun j hj k τ => by simp only [hFj j hj]; exact (mom j hj k τ).1)
    (fun j => D * B (stageLen t j) ^ 2) hRm (fun j => c / B (l j))
    (fun j => B (l j) / c * (m j * Real.log (max C 1) + 2 * (u + j)))
    (fun j hj => div_pos hc (hBl j hj)) C
    (fun j hj k τ => by simp only [hFj j hj]; exact (mom j hj k τ).2)
  -- the sum of the cost levels
  have sumT : ∑ j ∈ Finset.range J, B (l j) / c * (m j * Real.log (max C 1) + 2 * (u + j)) ≤
      K₂ * B t * u ^ k₁ := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
      (hK₂ u t (max t₀ t₁) J hu ht (le_max_left _ _) hJ)
    rw [hlj j (Finset.mem_range.mp hj)]
  -- the event of the statement lies in that of `stages_walk`
  have hcum0 : cumul m 0 = 0 := by simp [cumul]
  refine le_trans (measure_mono ?_) (SW.trans ?_)
  · intro q hq
    simp only [Set.mem_ofPred_eq] at hq ⊢
    refine ⟨?_, fun hgood => hq ⟨hgood.1, ?_⟩⟩
    · rw [hcum0]
      simpa [walkG, stageLen] using hxy
    · have h2 := hgood.2
      rw [hcum0] at h2
      simp only [walkG, sub_zero] at h2
      exact h2.trans sumT
  · -- the probabilities
    set e : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (exp (-(2 * (u + j))))
    have term : ∀ j ∈ Finset.range J,
        (1 + K') * ENNReal.ofReal (exp (-(lam * (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2)))) +
          ENNReal.ofReal C ^ m j * ENNReal.ofReal (exp (-(c / B (l j) *
            (B (l j) / c * (m j * Real.log (max C 1) + 2 * (u + j)))))) ≤ (2 + K') * e j := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have a1 : ENNReal.ofReal (exp (-(lam * (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2)))) ≤
          e j := ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith [hfail j hj']))
      have a2 := cost_tail (s := 2 * (u + j)) (hBl j hj') hc (C := C) (m j)
      calc _ ≤ (1 + K') * e j + e j := add_le_add (by gcongr) a2
        _ = (2 + K') * e j := by ring
    have hsum : ∑ j ∈ Finset.range J, e j ≤ ENNReal.ofReal (2 * exp (-u)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (geom_tail (by linarith) J)
    calc ∑ j ∈ Finset.range J, ((1 + K') * ENNReal.ofReal (exp (-(lam *
            (D * B (stageLen t (j + 1)) ^ 2 / B (l j) ^ 2)))) +
          ENNReal.ofReal C ^ m j * ENNReal.ofReal (exp (-(c / B (l j) *
            (B (l j) / c * (m j * Real.log (max C 1) + 2 * (u + j)))))))
        ≤ ∑ j ∈ Finset.range J, (2 + K') * e j := Finset.sum_le_sum term
      _ = (2 + K') * ∑ j ∈ Finset.range J, e j := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 + K') * ENNReal.ofReal (2 * exp (-u)) := by gcongr
      _ = ENNReal.ofReal ((2 + K'.toReal) * 2 * exp (-u)) := by
          rw [mul_assoc, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 + K'.toReal),
            ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK'fin,
            ENNReal.ofReal_ofNat]

end Selectors

end TetrominoDeposition.Ring.Join
