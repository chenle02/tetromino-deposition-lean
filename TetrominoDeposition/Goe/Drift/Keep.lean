/-
Le Chen. T:goe-flat: every constant drift is preserved by an evolution (`DriftKept`).
The law of the output with the drift p on a long interval is compared, by the change of
measure, with the law of the input. Averages over many blocks identify the law of one block.
Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Drift.Blocks
import TetrominoDeposition.Goe.Line.Small
import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.Drift

/-! ### The output on the rational inputs -/

/-- The output computed on the rational inputs. -/
def out (p : (ℝ → ℝ → ℝ) × (ℝ → ℝ)) (y : ℝ) : ℝ := ⨆ q : ℚ, p.2 q + p.1 q y

lemma out_meas : Measurable out := measurable_pi_iff.2 fun y => Measurable.iSup fun q =>
  ((measurable_pi_apply (q : ℝ)).comp measurable_snd).add
    ((measurable_pi_apply y).comp ((measurable_pi_apply (q : ℝ)).comp measurable_fst))

lemma forward_out {k : ℝ → ℝ → ℝ} {H : ℝ → ℝ} (hk : Continuous (uncurry k)) (hH : Continuous H) :
    forward k H = out (k, H) := funext fun y => Supply.forward_rat hk hH y

variable {Ω S S' : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace S']
  {P : Measure Ω} {Q : Measure S} {Q' : Measure S'} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] {K : Ω → Field} {V : ℝ≥0} {B : S → ℝ → ℝ}
  {B' : S' → ℝ → ℝ}

lemma line_cont (p : ℝ) : Continuous fun x : ℝ => p * x := by fun_prop

lemma lip_line (p : ℝ) : LipschitzWith ‖p‖₊ fun x : ℝ => p * x :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; rfl

/-! ### Another site, and another copy of the input -/

/-- The kernel seen from the site c. -/
def shiftK (c : ℝ) (k : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun x y => k (x + c) (y + c)

omit [IsProbabilityMeasure P] in
/-- **The law seen from another site.** The step seen from c, with the input seen from c, has the
law of the step with any motion of the same rate. -/
theorem pair_law (e : Evolution P K V) (hB : LineBrownian Q V B) (hB' : LineBrownian Q' V B')
    (h p c : ℝ) :
    (P.prod Q).map (Prod.map (fun ω => shiftK c (stepsOf K h ω))
        fun s z => B s (z + c) - B s c + p * z) =
      (P.prod Q').map (Prod.map (stepsOf K h) fun s z => B' s z + p * z) := by
  have m1 : Measurable fun ω => shiftK c (stepsOf K h ω) :=
    measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b =>
      (measurable_pi_apply (b + c)).comp
        ((measurable_pi_apply (a + c)).comp (Supply.steps_meas e h))
  have hs := Supply.line_shift hB c
  have mA : Measurable fun (H : ℝ → ℝ) z => H z + p * z :=
    measurable_pi_iff.2 fun z => (measurable_pi_apply z).add_const _
  rw [← Measure.map_prod_map P Q m1 (drift_meas hs _),
    ← Measure.map_prod_map P Q' (Supply.steps_meas e h) (drift_meas hB' _)]
  congr 1
  · exact (Supply.steps_shift e h c).map_eq
  · have u := congrArg (Measure.map fun (H : ℝ → ℝ) z => H z + p * z) (Line.line_unique hs hB')
    rwa [Measure.map_map mA hs.measurable, Measure.map_map mA hB'.measurable] at u

/-- The output seen from the site c. -/
lemma output_shift {k : ℝ → ℝ → ℝ} {b : ℝ → ℝ} (p c x : ℝ)
    (bd : BddAbove (range fun z => b z + p * z + k z (x + c))) :
    forward (shiftK c k) (fun z => b (z + c) - b c + p * z) x =
      forward k (fun z => b z + p * z) (x + c) - (b c + p * c) := by
  unfold forward
  rw [sub_eq_add_neg]
  refine Eq.symm (((OrderIso.addRight (-(b c + p * c))).map_ciSup bd).trans ?_)
  rw [← (Equiv.addRight c).iSup_comp]
  refine iSup_congr fun z => ?_
  simp only [Equiv.coe_addRight, OrderIso.addRight_apply, shiftK]
  ring

/-! ### One output -/

omit [IsProbabilityMeasure P] in
/-- The bound on one step at one output, for all drifts with one Lipschitz constant. -/
theorem site_tail {k : ℝ → Ω → ℝ → ℝ → ℝ} (t : StepTail P k V) (hB : LineBrownian Q V B) (A : ℝ≥0)
    {h : ℝ} (hh : 0 < h) : ∃ (D : ℝ) (n : ℕ), 0 < D ∧ ∀ g : ℝ → ℝ, LipschitzWith A g →
      ∀ y u : ℝ, 1 ≤ u → (P.prod Q) {q | ¬ ((∃ x, |x - y| ≤ D * u ^ n ∧
          IsMaxOn (fun x => B q.2 x + g x + k h q.1 x y) univ x) ∧
        |forward (k h q.1) (fun x => B q.2 x + g x) y - (B q.2 y + g y)| ≤ D * u ^ n)} ≤
        ENNReal.ofReal (D * Real.exp (-u)) := by
  obtain ⟨C, n, hC, H⟩ := t (A * h ^ (1 / 3 : ℝ))
  have r1 : 0 < h ^ (1 / 3 : ℝ) := by positivity
  have r2 : 0 < h ^ (2 / 3 : ℝ) := by positivity
  refine ⟨C * (1 + h ^ (1 / 3 : ℝ) + h ^ (2 / 3 : ℝ)), n, by positivity, fun g hg y u hu => ?_⟩
  refine le_trans (measure_mono ?_) ((H S Q B hB A g hg h y u hh le_rfl hu).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · intro q hq good
    obtain ⟨⟨x, hx, mx⟩, cur, near⟩ := good y ⟨le_rfl, by linarith⟩ univ isClosed_univ (mem_univ y)
    have w : windowOutput (k h q.1) univ (fun x => B q.2 x + g x) y =
        forward (k h q.1) (fun x => B q.2 x + g x) y :=
      (Equiv.Set.univ ℝ).iSup_congr fun _ => rfl
    rw [w] at cur
    refine hq ⟨⟨x, (near x hx mx).trans ?_, mx⟩, cur.trans ?_⟩
    · have : C * h ^ (2 / 3 : ℝ) ≤ C * (1 + h ^ (1 / 3 : ℝ) + h ^ (2 / 3 : ℝ)) := by
        gcongr; linarith
      gcongr
    · have : C * h ^ (1 / 3 : ℝ) ≤ C * (1 + h ^ (1 / 3 : ℝ) + h ^ (2 / 3 : ℝ)) := by
        gcongr; linarith
      gcongr
  · have : C ≤ C * (1 + h ^ (1 / 3 : ℝ) + h ^ (2 / 3 : ℝ)) := by nlinarith
    gcongr

/-- Two inputs that agree near the maximizers of both give the same output. -/
lemma forward_same {k : ℝ → ℝ → ℝ} {H H' : ℝ → ℝ} {y ρ : ℝ} (e : ∀ x, |x - y| ≤ ρ → H x = H' x)
    (h : ∃ x, |x - y| ≤ ρ ∧ IsMaxOn (fun x => H x + k x y) univ x)
    (h' : ∃ x, |x - y| ≤ ρ ∧ IsMaxOn (fun x => H' x + k x y) univ x) :
    forward k H y = forward k H' y := by
  obtain ⟨x, hx, mx⟩ := h
  obtain ⟨x', hx', mx'⟩ := h'
  have v {G : ℝ → ℝ} {x : ℝ} (m : IsMaxOn (fun x => G x + k x y) univ x) :
      forward k G y = G x + k x y :=
    le_antisymm (ciSup_le fun z => m (mem_univ z)) (le_ciSup (f := fun x => G x + k x y)
      ⟨_, by rintro _ ⟨z, rfl⟩; exact m (mem_univ z)⟩ x)
  rw [v mx, v mx']
  refine le_antisymm ?_ ?_
  · rw [e x hx]; exact mx' (mem_univ x)
  · rw [← e x' hx']; exact mx (mem_univ x')

/-! ### The change of measure -/

lemma small_exp {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) : ∃ u : ℝ, 1 ≤ u ∧ c * Real.exp (-u) ≤ ε := by
  refine ⟨1 + c / ε, by have : 0 ≤ c / ε := by positivity
                        linarith, ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (1 + c / ε)
  calc c = ε * (c / ε) := by field_simp
    _ ≤ ε * Real.exp (1 + c / ε) := by gcongr; linarith

variable {I : Finset ℝ} {E : Set (I → ℝ)}

lemma avg_diff (w : ℝ) (N : ℕ) (Y Y' : ℝ → ℝ) :
    ENNReal.ofReal |avg I E w N Y - avg I E w N Y'| ≤ 1 := by
  have a := avg_mem (I := I) (E := E) w N Y
  have b := avg_mem (I := I) (E := E) w N Y'
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩)

lemma avg_congr {w : ℝ} {N : ℕ} {Y Y' : ℝ → ℝ} (z : ℝ) (h : ∀ x, Y x = Y' x - z) :
    avg I E w N Y = avg I E w N Y' := by
  unfold avg
  congr 1
  exact Finset.sum_congr rfl fun i _ => test_congr fun x _ => by rw [h, h]; ring

lemma weight_nonneg_mul {β x y : ℝ} (h : x ≤ β + y) :
    ENNReal.ofReal (Real.exp x) ≤ ENNReal.ofReal (Real.exp β) * ENNReal.ofReal (Real.exp y) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)

/-- The weight of a path. -/
def wt (V : ℝ≥0) (p a b : ℝ) (H : ℝ → ℝ) : ℝ≥0∞ := ENNReal.ofReal (driftWeight V p a b H)

lemma wt_le {p a b l : ℝ} (hV : 0 < V) {H Y : ℝ → ℝ} (ha : |Y a - H a| ≤ l) (hb : |Y b - H b| ≤ l) :
    wt V p a b H ≤ ENNReal.ofReal (Real.exp (|p| / V * (2 * l))) * wt V p a b Y := by
  have V0 : (0 : ℝ) < V := by exact_mod_cast hV
  have q1 : |(H b - H a) - (Y b - Y a)| ≤ 2 * l := by
    have := abs_le.1 ha
    have := abs_le.1 hb
    rw [abs_le]
    constructor <;> linarith
  have q2 : p / V * ((H b - H a) - (Y b - Y a)) ≤ |p| / V * (2 * l) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos V0]
    gcongr
  have q3 : p / V * ((H b - H a) - (Y b - Y a)) =
    p / V * (H b - H a) - p / V * (Y b - Y a) := by ring
  unfold wt driftWeight
  exact weight_nonneg_mul (by linarith)

omit [IsProbabilityMeasure P] in
/-- The change of measure with an independent kernel. -/
lemma tilt_prod (dr : LineDrift) (hV : 0 < V) (hB : LineBrownian Q V B) {k : Ω → ℝ → ℝ → ℝ}
    (mk : Measurable k) (p : ℝ) {a b : ℝ} (hab : a ≤ b) {Ψ : (ℝ → ℝ → ℝ) × (ℝ → ℝ) → ℝ≥0∞}
    (mΨ : Measurable Ψ) :
    ∫⁻ q : Ω × S, Ψ (k q.1, fun x => B q.2 x + ramp p a b x) ∂P.prod Q =
      ∫⁻ q : Ω × S, wt V p a b (B q.2) * Ψ (k q.1, B q.2) ∂P.prod Q := by
  have a1 : Measurable fun q : Ω × S => Ψ (k q.1, fun x => B q.2 x + ramp p a b x) :=
    mΨ.comp ((mk.comp measurable_fst).prodMk ((drift_meas hB _).comp measurable_snd))
  have a2 : Measurable fun q : Ω × S => wt V p a b (B q.2) * Ψ (k q.1, B q.2) :=
    (((weight_meas V p a b).comp hB.measurable).comp measurable_snd).mul
      (mΨ.comp ((mk.comp measurable_fst).prodMk (hB.measurable.comp measurable_snd)))
  rw [lintegral_prod _ a1.aemeasurable, lintegral_prod _ a2.aemeasurable]
  exact lintegral_congr fun ω => tilt (Φ := fun H => Ψ (k ω, H)) dr hV hB p hab
    (mΨ.comp measurable_prodMk_left)

/-- The kernels and inputs where the weight of the input is much larger than that of the output. -/
def heavy (V : ℝ≥0) (p a b β : ℝ) : Set ((ℝ → ℝ → ℝ) × (ℝ → ℝ)) :=
  {z | ENNReal.ofReal (Real.exp β) * wt V p a b (out z) < wt V p a b z.2}

lemma heavy_meas (V : ℝ≥0) (p a b β : ℝ) : MeasurableSet (heavy V p a b β) :=
  measurableSet_lt (((weight_meas V p a b).comp out_meas).const_mul _)
    ((weight_meas V p a b).comp measurable_snd)

omit [IsProbabilityMeasure P] in
/-- They have small probability under the drifted input. -/
lemma heavy_small (e : Evolution P K V) (t : StepTail P (stepsOf K) V) (hV : 0 < V)
    (hB : LineBrownian Q V B) {h : ℝ} (hh : 0 < h) (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, ∀ a b : ℝ, (P.prod Q) ((fun q : Ω × S =>
      (stepsOf K h q.1, fun x => B q.2 x + ramp p a b x)) ⁻¹' heavy V p a b β) ≤
        ENNReal.ofReal ε := by
  obtain ⟨D, n, hD, T⟩ := site_tail t hB ‖p‖₊ hh
  obtain ⟨u, hu, small⟩ := small_exp (c := 2 * D) (by positivity) hε
  refine ⟨|p| / V * (2 * (D * u ^ n)), fun a b => ?_⟩
  refine (measure_mono fun q hq => ?_).trans ((measure_union_le _ _).trans ((add_le_add
    (T _ (ramp_lip p a b) a u hu) (T _ (ramp_lip p a b) b u hu)).trans ?_))
  · by_contra f
    simp only [mem_union, not_or] at f
    have ja := (not_not.1 f.1).2
    have jb := (not_not.1 f.2).2
    have e0 : forward (stepsOf K h q.1) (fun x => B q.2 x + ramp p a b x) =
        out (stepsOf K h q.1, fun x => B q.2 x + ramp p a b x) :=
      forward_out (Supply.steps_cont e hh q.1)
        ((hB.continuous q.2).add (ramp_lip p a b).continuous)
    rw [e0] at ja jb
    exact absurd (wt_le (p := p) (H := fun x => B q.2 x + ramp p a b x) hV ja jb) (not_le.2 hq)
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The distance of the average from m. -/
def dev (I : Finset ℝ) (E : Set (I → ℝ)) (w : ℝ) (N : ℕ) (m : ℝ) (Y : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |avg I E w N Y - m|

lemma dev_meas (hE : MeasurableSet E) (w : ℝ) (N : ℕ) (m : ℝ) : Measurable (dev I E w N m) :=
  ENNReal.measurable_ofReal.comp
    (continuous_abs.measurable.comp ((avg_meas hE w N).sub_const m))

lemma dev_le (w : ℝ) (N : ℕ) {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (Y : ℝ → ℝ) :
    dev I E w N m Y ≤ 1 := by
  have := avg_mem (I := I) (E := E) w N Y
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith [this.1, hm.2], by linarith [this.2, hm.1]⟩)

omit [IsProbabilityMeasure P] in
/-- Without drift the output has the law of the input, so the weighted averages agree. -/
lemma zero_weighted (e : Evolution P K V) (dr : LineDrift) (hV : 0 < V) (hB : LineBrownian Q V B)
    {h : ℝ} (hh : 0 < h) (p : ℝ) (hE : MeasurableSet E) (w m : ℝ) (N : ℕ) {a b : ℝ}
    (hab : a ≤ b) :
    ∫⁻ q : Ω × S, wt V p a b (out (stepsOf K h q.1, B q.2)) *
      dev I E w N m (out (stepsOf K h q.1, B q.2)) ∂P.prod Q =
        ∫⁻ s, dev I E w N m (fun x => B s x + ramp p a b x) ∂Q := by
  have mΘ := dev_meas (I := I) hE w N m
  have zd := (e.zeroDrift h hh S Q B hB).comp ((weight_meas V p a b).mul mΘ)
  rw [tilt dr hV hB p hab mΘ]
  refine Eq.trans ?_ zd.lintegral_eq
  refine lintegral_congr fun q => ?_
  have e1 : out (stepsOf K h q.1, B q.2) = forward (step h (K q.1)) (B q.2) :=
    (forward_out (Supply.steps_cont e hh q.1) (hB.continuous q.2)).symm
  rw [e1]
  set Y := forward (step h (K q.1)) (B q.2)
  change wt V p a b Y * dev I E w N m Y =
    wt V p a b (fun y => Y y - Y 0) * dev I E w N m (fun y => Y y - Y 0)
  congr 1
  · unfold wt driftWeight
    simp only [sub_sub_sub_cancel_right]
  · unfold dev
    rw [avg_congr (Y := fun y => Y y - Y 0) (Y 0) fun x => rfl]

/-- The integral of an indicator along a map is the measure of the preimage. -/
lemma indicator_along {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ] {μ : Measure α}
    {F : α → γ} (mF : Measurable F) {X : Set γ} (mX : MeasurableSet X) :
    ∫⁻ x, X.indicator (fun _ => (1 : ℝ≥0∞)) (F x) ∂μ = μ (F ⁻¹' X) := by
  rw [← lintegral_map (measurable_const.indicator mX) mF, lintegral_indicator_const mX, one_mul,
    Measure.map_apply mF mX]

/-- Off the heavy set, the weight of the input is bounded by that of the output. -/
lemma heavy_split (p a b β w : ℝ) (N : ℕ) {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (z : (ℝ → ℝ → ℝ) × (ℝ → ℝ)) : wt V p a b z.2 * dev I E w N m (out z) ≤
      wt V p a b z.2 * (heavy V p a b β).indicator (fun _ => 1) z +
        ENNReal.ofReal (Real.exp β) * (wt V p a b (out z) * dev I E w N m (out z)) := by
  by_cases hz : z ∈ heavy V p a b β
  · rw [indicator_of_mem hz]
    exact (mul_le_mul_right (dev_le w N hm _) _).trans (le_add_right le_rfl)
  · rw [indicator_of_notMem hz, mul_zero, zero_add, ← mul_assoc]
    exact mul_le_mul_left (not_lt.1 hz) _

omit [IsProbabilityMeasure P] in
/-- **The averages of the output**, with the drift on [a,b], are close to m when those of the
input are. -/
theorem output_close (e : Evolution P K V) (t : StepTail P (stepsOf K) V) (dr : LineDrift)
    (hV : 0 < V) (hB : LineBrownian Q V B) {h : ℝ} (hh : 0 < h) (p : ℝ) (hE : MeasurableSet E)
    {ε : ℝ} (hε : 0 < ε) : ∃ β : ℝ, ∀ (w m : ℝ) (N : ℕ) (a b : ℝ), a ≤ b → m ∈ Icc (0 : ℝ) 1 →
      ∫⁻ q : Ω × S, dev I E w N m
          (forward (stepsOf K h q.1) fun x => B q.2 x + ramp p a b x) ∂P.prod Q ≤
        ENNReal.ofReal ε + ENNReal.ofReal (Real.exp β) *
          ∫⁻ s, dev I E w N m (fun x => B s x + ramp p a b x) ∂Q := by
  obtain ⟨β, hβ⟩ := heavy_small e t hV hB hh p hε
  refine ⟨β, fun w m N a b hab hm => ?_⟩
  have mk := Supply.steps_meas e h
  have mΘ := dev_meas (I := I) hE w N m
  have mX := heavy_meas V p a b β
  have mI : Measurable ((heavy V p a b β).indicator fun _ => (1 : ℝ≥0∞)) :=
    measurable_const.indicator mX
  have m1 : Measurable fun q : Ω × S => (stepsOf K h q.1, B q.2) :=
    (mk.comp measurable_fst).prodMk (hB.measurable.comp measurable_snd)
  have m2 : Measurable fun q : Ω × S => (stepsOf K h q.1, fun x => B q.2 x + ramp p a b x) :=
    (mk.comp measurable_fst).prodMk ((drift_meas hB _).comp measurable_snd)
  have part1 : ∫⁻ q : Ω × S, wt V p a b (B q.2) *
      (heavy V p a b β).indicator (fun _ => 1) (stepsOf K h q.1, B q.2) ∂P.prod Q ≤
        ENNReal.ofReal ε := by
    rw [← tilt_prod dr hV hB mk p hab mI]
    exact (indicator_along m2 mX).trans_le (hβ a b)
  have ma : Measurable fun q : Ω × S => wt V p a b (B q.2) *
      (heavy V p a b β).indicator (fun _ => 1) (stepsOf K h q.1, B q.2) :=
    (((weight_meas V p a b).comp hB.measurable).comp measurable_snd).mul (mI.comp m1)
  have mb : Measurable fun q : Ω × S => wt V p a b (out (stepsOf K h q.1, B q.2)) *
      dev I E w N m (out (stepsOf K h q.1, B q.2)) :=
    (((weight_meas V p a b).comp out_meas).comp m1).mul ((mΘ.comp out_meas).comp m1)
  calc _ = ∫⁻ q : Ω × S, dev I E w N m
          (out (stepsOf K h q.1, fun x => B q.2 x + ramp p a b x)) ∂P.prod Q :=
        lintegral_congr fun q => congrArg _ (forward_out (Supply.steps_cont e hh q.1)
          ((hB.continuous q.2).add (ramp_lip p a b).continuous))
    _ = ∫⁻ q : Ω × S, wt V p a b (B q.2) * dev I E w N m (out (stepsOf K h q.1, B q.2))
          ∂P.prod Q := tilt_prod dr hV hB mk p hab (mΘ.comp out_meas)
    _ ≤ ∫⁻ q : Ω × S, (wt V p a b (B q.2) *
          (heavy V p a b β).indicator (fun _ => 1) (stepsOf K h q.1, B q.2) +
          ENNReal.ofReal (Real.exp β) * (wt V p a b (out (stepsOf K h q.1, B q.2)) *
            dev I E w N m (out (stepsOf K h q.1, B q.2)))) ∂P.prod Q :=
        lintegral_mono fun q => heavy_split p a b β w N hm (stepsOf K h q.1, B q.2)
    _ ≤ _ := by
        rw [lintegral_add_left ma, lintegral_const_mul _ mb,
          zero_weighted e dr hV hB hh p hE w m N hab]
        exact add_le_add part1 le_rfl

/-! ### The law of the output -/

omit [IsProbabilityMeasure P] in
/-- The mean of a test of the output does not depend on the centre. -/
lemma output_test (e : Evolution P K V) (oc : OutputContinuous P (stepsOf K) V)
    (hB : LineBrownian Q V B) {h : ℝ} (hh : 0 < h) (p c : ℝ) (hE : MeasurableSet E) :
    ∫ q : Ω × S, test I E c (forward (stepsOf K h q.1) fun x => B q.2 x + p * x) ∂P.prod Q =
      ∫ q : Ω × S, test I E 0 (forward (stepsOf K h q.1) fun x => B q.2 x + p * x) ∂P.prod Q := by
  have mk := Supply.steps_meas e h
  have ck (ω : Ω) := Supply.steps_cont e hh ω
  have cs (ω : Ω) : Continuous (uncurry (shiftK c (stepsOf K h ω))) :=
    (ck ω).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + c, p.2 + c))
  have hs := Supply.line_shift hB c
  have ms : Measurable fun ω => shiftK c (stepsOf K h ω) :=
    measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b =>
      (measurable_pi_apply (b + c)).comp ((measurable_pi_apply (a + c)).comp mk)
  have mG : Measurable fun z => test I E 0 (out z) := (test_meas hE 0).comp out_meas
  have law := pair_law e hB hB h p c
  have i1 := integral_map (μ := P.prod Q) (ms.prodMap (drift_meas hs fun z => p * z)).aemeasurable
    mG.aestronglyMeasurable
  have i2 := integral_map (μ := P.prod Q) (mk.prodMap (drift_meas hB fun z => p * z)).aemeasurable
    mG.aestronglyMeasurable
  rw [law, i2] at i1
  refine Eq.trans ?_ (i1.symm.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [oc S Q B hB _ _ (lip_line p) h hh] with q hq
    change _ = test I E 0
      (out (shiftK c (stepsOf K h q.1), fun z => B q.2 (z + c) - B q.2 c + p * z))
    have f1 : forward (shiftK c (stepsOf K h q.1)) (fun z => B q.2 (z + c) - B q.2 c + p * z) =
        out (shiftK c (stepsOf K h q.1), fun z => B q.2 (z + c) - B q.2 c + p * z) :=
      forward_out (cs q.1) ((hs.continuous q.2).add (line_cont p))
    rw [← f1]
    refine test_congr fun x _ => ?_
    rw [output_shift p c (x + 0) (hq.1 _), output_shift p c 0 (hq.1 _)]
    simp only [add_zero, zero_add]
    ring
  · refine integral_congr_ae (.of_forall fun q => ?_)
    change test I E 0 (out (stepsOf K h q.1, fun z => B q.2 z + p * z)) = _
    have f1 : forward (stepsOf K h q.1) (fun z => B q.2 z + p * z) =
        out (stepsOf K h q.1, fun z => B q.2 z + p * z) :=
      forward_out (ck q.1) ((hB.continuous q.2).add (line_cont p))
    rw [← f1]

/-- **One block of the output** has the law of the motion with drift p. -/
theorem kept_test (e : Evolution P K V) (t : StepTail P (stepsOf K) V)
    (oc : OutputContinuous P (stepsOf K) V) (dr : LineDrift)
    (hV : 0 < V) (hB : LineBrownian Q V B) {h : ℝ} (hh : 0 < h) (p : ℝ) (hE : MeasurableSet E) :
    ∫ q : Ω × S, test I E 0 (forward (stepsOf K h q.1) fun x => B q.2 x + p * x) ∂P.prod Q =
      ∫ s, test I E 0 (fun x => B s x + p * x) ∂Q := by
  set m' := ∫ q : Ω × S, test I E 0 (forward (stepsOf K h q.1) fun x => B q.2 x + p * x) ∂P.prod Q
  set m := ∫ s, test I E 0 (fun x => B s x + p * x) ∂Q with hm
  have mk := Supply.steps_meas e h
  have ck (ω : Ω) := Supply.steps_cont e hh ω
  have m01 : m ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun s => (test_mem _ _).1, ?_⟩
    have i : Integrable (fun s => test I E 0 fun x => B s x + p * x) Q :=
      Integrable.of_bound ((test_meas hE 0).comp (drift_meas hB _)).aestronglyMeasurable 1
        (.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (test_mem _ _).1]; exact (test_mem _ _).2)
    refine (integral_mono i (integrable_const 1) fun s => (test_mem _ _).2).trans (by simp)
  -- the output with the full drift, on the product space
  let Y (q : Ω × S) : ℝ → ℝ := forward (stepsOf K h q.1) fun x => B q.2 x + p * x
  have mY : Measurable Y := by
    have eY : Y = fun q => out (stepsOf K h q.1, fun x => B q.2 x + p * x) :=
      funext fun q => forward_out (ck q.1) ((hB.continuous q.2).add (line_cont p))
    rw [eY]
    exact out_meas.comp ((mk.comp measurable_fst).prodMk ((drift_meas hB _).comp measurable_snd))
  have iT (c : ℝ) : Integrable (fun q => test I E c (Y q)) (P.prod Q) :=
    Integrable.of_bound ((test_meas hE c).comp mY).aestronglyMeasurable 1 (.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (test_mem _ _).1]; exact (test_mem _ _).2)
  obtain ⟨w, hw, hI⟩ : ∃ w : ℝ, 0 < w ∧ ∀ x ∈ I, |x| ≤ w := by
    refine ⟨1 + ∑ x ∈ I, |x|, by positivity, fun x hx => ?_⟩
    have := Finset.single_le_sum (f := fun x : ℝ => |x|) (fun _ _ => abs_nonneg _) hx
    linarith
  by_contra ne
  have gap : 0 < |m' - m| := abs_pos.2 (sub_ne_zero.2 ne)
  set ε := |m' - m| / 4 with hε
  have ε0 : 0 < ε := by positivity
  obtain ⟨β, hβ⟩ := output_close (I := I) (E := E) e t dr hV hB hh p hE ε0
  -- the number of blocks
  set N : ℕ := ⌈(Real.exp β / ε) ^ 2⌉₊ + 1 with hNd
  have N0 : 0 < N := Nat.succ_pos _
  have NR : (0 : ℝ) < N := by exact_mod_cast N0
  have hN : Real.exp β * (1 / √N) ≤ ε := by
    have : Real.exp β / ε ≤ √N := by
      refine Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans ?_)
      rw [hNd]; push_cast; linarith
    rw [mul_one_div, div_le_iff₀ (Real.sqrt_pos.2 NR)]
    rwa [div_le_iff₀ ε0, mul_comm] at this
  -- the sites
  let F : Finset ℝ := (Finset.univ ×ˢ I).image (fun z : Fin N × ℝ => z.2 + (z.1 : ℕ) * (2 * w)) ∪
    Finset.univ.image fun i : Fin N => ((i : ℕ) : ℝ) * (2 * w)
  obtain ⟨D, n, hD, T⟩ := site_tail t hB ‖p‖₊ hh
  obtain ⟨u, hu, small⟩ := small_exp (c := F.card * (2 * D)) (by positivity) ε0
  set l := D * u ^ n with hl
  have l0 : 0 < l := by positivity
  set a := -w - l
  set b := N * (2 * w) + l
  have ha : a ≤ 0 := by simp only [a]; linarith
  have hb : 0 ≤ b := by simp only [b]; positivity
  have inF {y : ℝ} (hy : y ∈ F) {x : ℝ} (hx : |x - y| ≤ l) : x ∈ Icc a b := by
    have hx := abs_le.1 hx
    have cN (i : Fin N) : ((i : ℕ) : ℝ) * (2 * w) + 2 * w ≤ N * (2 * w) := by
      have : ((i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast i.2
      calc ((i : ℕ) : ℝ) * (2 * w) + 2 * w = ((i : ℕ) + 1 : ℝ) * (2 * w) := by ring
        _ ≤ _ := by gcongr
    have yb : -w ≤ y ∧ y ≤ N * (2 * w) := by
      rcases Finset.mem_union.1 hy with h | h
      · obtain ⟨⟨i, x⟩, hz, rfl⟩ := Finset.mem_image.1 h
        have hx := abs_le.1 (hI x (Finset.mem_product.1 hz).2)
        have : 0 ≤ ((i : ℕ) : ℝ) * (2 * w) := by positivity
        constructor <;> simp only <;> linarith [cN i, hx.1, hx.2]
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
        have : 0 ≤ ((i : ℕ) : ℝ) * (2 * w) := by positivity
        constructor <;> linarith [cN i]
    constructor <;> simp only [a, b] <;> linarith [yb.1, yb.2]
  let Yc (q : Ω × S) : ℝ → ℝ := forward (stepsOf K h q.1) fun x => B q.2 x + ramp p a b x
  let bad (g : ℝ → ℝ) (y : ℝ) : Set (Ω × S) := {q | ¬ ((∃ x, |x - y| ≤ D * u ^ n ∧
      IsMaxOn (fun x => B q.2 x + g x + stepsOf K h q.1 x y) univ x) ∧
    |forward (stepsOf K h q.1) (fun x => B q.2 x + g x) y - (B q.2 y + g y)| ≤ D * u ^ n)}
  let Z : Set (Ω × S) := ⋃ y ∈ F, bad (fun x => p * x) y ∪ bad (ramp p a b) y
  have hZ : (P.prod Q) Z ≤ ENNReal.ofReal ε := by
    refine (measure_biUnion_finset_le F _).trans ?_
    refine (Finset.sum_le_sum fun y _ => (measure_union_le _ _).trans (add_le_add
      (T _ (lip_line p) y u hu) (T _ (ramp_lip p a b) y u hu))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring)) small)
  have same (q : Ω × S) (hq : q ∉ Z) : avg I E w N (Y q) = avg I E w N (Yc q) := by
    have eq (y : ℝ) (hy : y ∈ F) : Y q y = Yc q y := by
      have f : q ∉ bad (fun x => p * x) y ∪ bad (ramp p a b) y := fun c =>
        hq (mem_biUnion hy c)
      simp only [mem_union, not_or] at f
      refine forward_same (ρ := l) (fun x hx => ?_) (not_not.1 f.1).1 (not_not.1 f.2).1
      rw [ramp_eq ha hb (inF hy hx)]
    unfold avg
    congr 1
    refine Finset.sum_congr rfl fun i _ => test_congr fun x hx => ?_
    rw [eq _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, x), by simp [hx], rfl⟩)),
      eq _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))]
  -- the mean of the averages
  have mean : ∫ q, avg I E w N (Y q) ∂P.prod Q = m' := by
    unfold avg
    rw [integral_div, integral_finsetSum _ fun i _ => iT _,
      Finset.sum_congr rfl fun i _ => output_test e oc hB hh p _ hE]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rfl
  have mA : Measurable fun q => avg I E w N (Y q) := (avg_meas hE w N).comp mY
  have iA : Integrable (fun q => avg I E w N (Y q)) (P.prod Q) :=
    Integrable.of_bound mA.aestronglyMeasurable 1 (.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (avg_mem _ _ _).1]; exact (avg_mem _ _ _).2)
  have first : ENNReal.ofReal |m' - m| ≤
      ∫⁻ q, ENNReal.ofReal |avg I E w N (Y q) - m| ∂P.prod Q := by
    have := eNorm_integral_le_lintegral_eNorm (μ := P.prod Q) fun q => avg I E w N (Y q) - m
    rw [integral_sub iA (integrable_const m), mean] at this
    simpa only [integral_const, probReal_univ, one_smul, Real.eNorm_eq_ofReal_abs] using this
  have third := hβ w m N a b (ha.trans hb) m01
  have fourth := blocks_close hV hB hE p hw hI N0 (a := a) (b := b)
    (by simp only [a]; linarith) (by simp only [b]; linarith)
  have second : ∫⁻ q, ENNReal.ofReal |avg I E w N (Y q) - m| ∂P.prod Q ≤
      ENNReal.ofReal ε + ∫⁻ q, ENNReal.ofReal |avg I E w N (Yc q) - m| ∂P.prod Q := by
    have mZ := measurableSet_toMeasurable (P.prod Q) Z
    refine (lintegral_mono (g := fun q => (toMeasurable (P.prod Q) Z).indicator (fun _ => 1) q +
      ENNReal.ofReal |avg I E w N (Yc q) - m|) fun q => ?_).trans ?_
    · by_cases hq : q ∈ toMeasurable (P.prod Q) Z
      · simp only [indicator_of_mem hq]
        refine le_trans ?_ (add_le_add (avg_diff (I := I) (E := E) w N (Y q) (Yc q)) le_rfl)
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      · simp only [indicator_of_notMem hq, zero_add]
        rw [same q fun c => hq (subset_toMeasurable _ _ c)]
    · rw [lintegral_add_left (measurable_const.indicator mZ)]
      refine add_le_add ?_ le_rfl
      rw [lintegral_indicator_const mZ, one_mul, measure_toMeasurable]
      exact hZ
  have total : ENNReal.ofReal |m' - m| ≤ ENNReal.ofReal (3 * ε) := by
    refine first.trans (second.trans ((add_le_add le_rfl third).trans ?_))
    refine (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right fourth _))).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add ε0.le (by positivity),
      ← ENNReal.ofReal_add ε0.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 total
  linarith

/-- **Every drift is preserved.** -/
theorem drift_kept (e : Evolution P K V) (t : StepTail P (stepsOf K) V)
    (oc : OutputContinuous P (stepsOf K) V) (dr : LineDrift) (hV : 0 < V) : DriftKept P K V := by
  intro h p hh S _ Q _ B hB
  have mk := Supply.steps_meas e h
  have ck (ω : Ω) := Supply.steps_cont e hh ω
  let Y (q : Ω × S) : ℝ → ℝ := forward (stepsOf K h q.1) fun x => B q.2 x + p * x
  have mY : Measurable Y := by
    have eY : Y = fun q => out (stepsOf K h q.1, fun x => B q.2 x + p * x) :=
      funext fun q => forward_out (ck q.1) ((hB.continuous q.2).add (line_cont p))
    rw [eY]
    exact out_meas.comp ((mk.comp measurable_fst).prodMk ((drift_meas hB _).comp measurable_snd))
  have mX : Measurable fun q y => Y q y - Y q 0 := measurable_pi_iff.2 fun y =>
    ((measurable_pi_apply y).comp mY).sub ((measurable_pi_apply 0).comp mY)
  have mD := drift_meas hB fun x => p * x
  refine ⟨mX.aemeasurable, mD.aemeasurable, ?_⟩
  have pr : IsProbabilityMeasure (Q.map fun s y => B s y + p * y) :=
    (Measure.isProbabilityMeasure_map_iff mD.aemeasurable).2 inferInstance
  have pr' : IsProbabilityMeasure ((P.prod Q).map fun q y => Y q y - Y q 0) :=
    (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).2 inferInstance
  refine IsProjectiveLimit.unique (P := fun J => (Q.map fun s y => B s y + p * y).map J.restrict)
    (fun J => ?_) fun J => rfl
  have r := Finset.measurable_restrict (X := fun _ : ℝ => ℝ) J
  change ((P.prod Q).map fun q y => Y q y - Y q 0).map J.restrict =
    (Q.map fun s y => B s y + p * y).map J.restrict
  have p1 := (Measure.isProbabilityMeasure_map_iff (μ := (P.prod Q).map fun q y => Y q y - Y q 0)
    r.aemeasurable).2 inferInstance
  have p2 := (Measure.isProbabilityMeasure_map_iff (μ := Q.map fun s y => B s y + p * y)
    r.aemeasurable).2 inferInstance
  refine Measure.ext fun E hE => ?_
  have key := kept_test (I := J) (E := E) e t oc dr hV hB hh p hE
  rw [Measure.map_map r mX, Measure.map_map r mD, Measure.map_apply (r.comp mX) hE,
    Measure.map_apply (r.comp mD) hE]
  have e1 : (fun q => test J E 0 (Y q)) =
      ((J.restrict ∘ fun q y => Y q y - Y q 0) ⁻¹' E).indicator fun _ => 1 := by
    ext q
    have : (fun x : J => Y q (x + 0) - Y q 0) = (J.restrict ∘ fun q y => Y q y - Y q 0) q := by
      ext x; simp [Finset.restrict]
    unfold test
    rw [this]
    rfl
  have e2 : (fun s => test J E 0 fun x => B s x + p * x) =
      ((J.restrict ∘ fun s y => B s y + p * y) ⁻¹' E).indicator fun _ => 1 := by
    ext s
    have : (fun x : J => B s (x + 0) + p * (x + 0) - (B s 0 + p * 0)) =
        (J.restrict ∘ fun s y => B s y + p * y) s := by
      ext x; simp [Finset.restrict, hB.pinned]
    unfold test
    rw [this]
    rfl
  change ∫ q, test J E 0 (Y q) ∂P.prod Q = _ at key
  rw [e1, e2, integral_indicator_const _ ((r.comp mX) hE),
    integral_indicator_const _ ((r.comp mD) hE)] at key
  simp only [smul_eq_mul, mul_one] at key
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key

end TetrominoDeposition.Goe.Drift
