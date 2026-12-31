/-
Le Chen. T:goe-flat: the mean current of an evolution is linear in time
(`CurrentLinear`). Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Drift.Keep
import TetrominoDeposition.Goe.Supply.TailMoment
import TetrominoDeposition.Goe.Line.Small

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe.Drift

/-! ### Additive functions of a positive time -/

/-- A function that is additive on the positive half line and bounded on (0,1] is linear. -/
theorem linear_of_additive {f : ℝ → ℝ} {C : ℝ}
    (add : ∀ a b : ℝ, 0 < a → 0 < b → f (a + b) = f a + f b)
    (bd : ∀ a : ℝ, 0 < a → a ≤ 1 → |f a| ≤ C) {h : ℝ} (hh : 0 < h) : f h = h * f 1 := by
  have mul (n : ℕ) {a : ℝ} (ha : 0 < a) : f (((n : ℝ) + 1) * a) = ((n : ℝ) + 1) * f a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have : ((n + 1 : ℕ) + 1 : ℝ) * a = ((n : ℝ) + 1) * a + a := by push_cast; ring
      rw [this, add _ _ (by positivity) ha, ih]
      push_cast; ring
  have key (n : ℕ) : ((n : ℝ) + 1) * |f h - h * f 1| ≤ C + |f 1| := by
    have N0 : 0 < ((n : ℝ) + 1) * h := by positivity
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ⌈((n : ℝ) + 1) * h⌉₊ = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 N0).ne'
    have r1 := Nat.le_ceil (((n : ℝ) + 1) * h)
    have r2 := Nat.ceil_lt_add_one N0.le
    rw [hm] at r1 r2
    push_cast at r1 r2
    set r := ((n : ℝ) + 1) * h - m with hr
    have r0 : 0 < r := by linarith
    have r3 : r ≤ 1 := by linarith
    have split : f (((n : ℝ) + 1) * h) = f r + m * f 1 := by
      rcases m with _ | m
      · simp [hr]
      · have : ((n : ℝ) + 1) * h = r + ((m : ℝ) + 1) * 1 := by rw [hr]; push_cast; ring
        rw [this, add _ _ r0 (by positivity), mul m one_pos]
        push_cast; ring
    rw [mul n hh] at split
    have e : ((n : ℝ) + 1) * (f h - h * f 1) = f r - r * f 1 := by
      have : m * f 1 = (((n : ℝ) + 1) * h - r) * f 1 := by rw [hr]; ring
      rw [this] at split
      linear_combination split
    have pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← abs_of_pos pos, ← abs_mul, e]
    refine (abs_sub _ _).trans (add_le_add (bd r r0 r3) ?_)
    rw [abs_mul, abs_of_pos r0]
    exact mul_le_of_le_one_left (abs_nonneg _) r3
  by_contra ne
  have gap : 0 < |f h - h * f 1| := abs_pos.2 (sub_ne_zero.2 ne)
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + |f 1|) / |f h - h * f 1|)
  rw [div_lt_iff₀ gap] at hn
  nlinarith [key n]

/-! ### Composition -/

/-- The output over two steps, seen from the output of the first one. -/
lemma forward_comp {k₁ k₂ k₃ : ℝ → ℝ → ℝ} {H : ℝ → ℝ}
    (c : ∀ x y, IsGreatest (range fun w => k₁ x w + k₂ w y) (k₃ x y))
    (b₁ : ∀ y, BddAbove (range fun x => H x + k₁ x y))
    (b₃ : ∀ y, BddAbove (range fun x => H x + k₃ x y)) (z y : ℝ) :
    forward k₃ H y = z + forward k₂ (fun w => forward k₁ H w - z) y := by
  have up (w : ℝ) : forward k₁ H w - z + k₂ w y ≤ forward k₃ H y - z := by
    have : forward k₁ H w ≤ forward k₃ H y - k₂ w y := ciSup_le fun x => by
      have a := (c x y).2 ⟨w, rfl⟩
      have b : H x + k₃ x y ≤ forward k₃ H y := le_ciSup (b₃ y) x
      simp only at a
      linarith
    linarith
  refine le_antisymm (ciSup_le fun x => ?_) ?_
  · obtain ⟨w, hw⟩ := (c x y).1
    have a : H x + k₁ x w ≤ forward k₁ H w := le_ciSup (b₁ w) x
    have b : forward k₁ H w - z + k₂ w y ≤ forward k₂ (fun w => forward k₁ H w - z) y :=
      le_ciSup (f := fun w => forward k₁ H w - z + k₂ w y)
        ⟨_, by rintro _ ⟨w, rfl⟩; exact up w⟩ w
    simp only at hw
    linarith
  · have : forward k₂ (fun w => forward k₁ H w - z) y ≤ forward k₃ H y - z := ciSup_le up
    linarith

/-- A variable on Ω is independent of a function of an independent variable and of S. -/
lemma map_indep {Ω S α β δ : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace δ] {P : Measure Ω} {Q : Measure S}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → α} {Z : Ω → β} {Φ : β × S → δ}
    (mX : Measurable X) (mZ : Measurable Z) (mΦ : Measurable Φ) (ind : IndepFun Z X P) :
    (P.prod Q).map (fun q => (X q.1, Φ (Z q.1, q.2))) =
      (P.map X).prod ((P.prod Q).map fun q => Φ (Z q.1, q.2)) := by
  have mY : Measurable fun q : Ω × S => Φ (Z q.1, q.2) :=
    mΦ.comp ((mZ.comp measurable_fst).prodMk measurable_snd)
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) mX.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P.prod Q) mY.aemeasurable).2 inferInstance
  refine (Measure.prod_eq fun A C hA hC => ?_).symm
  have mp : Measurable fun q : Ω × S => (X q.1, Φ (Z q.1, q.2)) :=
    (mX.comp measurable_fst).prodMk mY
  rw [Measure.map_apply mp (hA.prod hC), Measure.map_apply mX hA, Measure.map_apply mY hC,
    Measure.prod_apply_symm (mp (hA.prod hC)), Measure.prod_apply_symm (mY hC),
    ← lintegral_const_mul _ (measurable_measure_prodMk_right (mY hC))]
  refine lintegral_congr fun s => ?_
  have mC : MeasurableSet ((fun z => Φ (z, s)) ⁻¹' C) := (mΦ.comp measurable_prodMk_right) hC
  have h := ind.measure_inter_preimage_eq_mul _ _ mC hA
  rw [mul_comm] at h
  rw [show (fun x : Ω => (x, s)) ⁻¹' ((fun q : Ω × S => (X q.1, Φ (Z q.1, q.2))) ⁻¹' A ×ˢ C) =
    Z ⁻¹' ((fun z => Φ (z, s)) ⁻¹' C) ∩ X ⁻¹' A from by ext x; simp [and_comm], h]
  rfl

/-! ### The mean current -/

variable {Ω S S' : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace S']
  {P : Measure Ω} {Q : Measure S} {Q' : Measure S'} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] {K : Ω → Field} {V : ℝ≥0} {B : S → ℝ → ℝ}
  {B' : S' → ℝ → ℝ}

/-- The current at x over the time h. -/
def current (K : Ω → Field) (B : S → ℝ → ℝ) (h p x : ℝ) (q : Ω × S) : ℝ :=
  forward (stepsOf K h q.1) (fun z => B q.2 z + p * z) x - (B q.2 x + p * x)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma output_meas (e : Evolution P K V) (hB : LineBrownian Q V B) {h : ℝ} (hh : 0 < h) (p : ℝ) :
    Measurable fun q : Ω × S => forward (stepsOf K h q.1) fun z => B q.2 z + p * z := by
  have eY : (fun q : Ω × S => forward (stepsOf K h q.1) fun z => B q.2 z + p * z) =
      fun q => out (stepsOf K h q.1, fun z => B q.2 z + p * z) :=
    funext fun q => forward_out (Supply.steps_cont e hh q.1)
      ((hB.continuous q.2).add (line_cont p))
  rw [eY]
  exact out_meas.comp (((Supply.steps_meas e h).comp measurable_fst).prodMk
    ((drift_meas hB _).comp measurable_snd))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma current_meas (e : Evolution P K V) (hB : LineBrownian Q V B) {h : ℝ} (hh : 0 < h)
    (p x : ℝ) : Measurable (current K B h p x) :=
  ((measurable_pi_apply x).comp (output_meas e hB hh p)).sub
    (((value_meas hB x).add_const _).comp measurable_snd)

/-- The bound on the second moment. -/
lemma current_bound (e : Evolution P K V) (t : StepTail P (stepsOf K) V) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (B : S → ℝ → ℝ), LineBrownian Q V B → ∀ h p x : ℝ, 0 < h → |p| * h ^ (1 / 3 : ℝ) ≤ M →
        eLpNorm (current K B h p x) 2 (P.prod Q) ≤ ENNReal.ofReal (C * h ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, hC, H⟩ := Supply.step_moment (fun h _ => Supply.steps_meas e h)
    (fun h hh ω => Supply.steps_cont e hh ω) t M
  refine ⟨C, hC, fun S _ Q _ B hB h p x hh hM => ?_⟩
  have := H S Q B hB ‖p‖₊ _ (lip_line p) h x hh (by simpa using hM) univ isClosed_univ (mem_univ x)
  have w : (fun q : Ω × S => windowOutput (stepsOf K h q.1) univ (fun z => B q.2 z + p * z) x -
      (B q.2 x + p * x)) = current K B h p x := by
    ext q
    exact congrArg (· - (B q.2 x + p * x)) ((Equiv.Set.univ ℝ).iSup_congr fun _ => rfl)
  rwa [w] at this

lemma current_integrable (e : Evolution P K V) (t : StepTail P (stepsOf K) V)
    (hB : LineBrownian Q V B) {h : ℝ} (hh : 0 < h) (p x : ℝ) :
    Integrable (current K B h p x) (P.prod Q) := by
  obtain ⟨C, -, H⟩ := current_bound e t (|p| * h ^ (1 / 3 : ℝ))
  have l : MemLp (current K B h p x) 2 (P.prod Q) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      ((H S Q B hB h p x hh le_rfl).trans_lt ENNReal.ofReal_lt_top)
  exact l.integrable one_le_two

lemma mean_le {X : Ω × S → ℝ} (mX : Measurable X) {c : ℝ} (hc : 0 ≤ c)
    (h : eLpNorm X 2 (P.prod Q) ≤ ENNReal.ofReal c) : |∫ q, X q ∂P.prod Q| ≤ c := by
  have a := eNorm_integral_le_lintegral_eNorm (μ := P.prod Q) X
  have m := mX.aestronglyMeasurable (μ := P.prod Q)
  have b : eLpNorm X 1 (P.prod Q) ≤ eLpNorm X 2 (P.prod Q) :=
    eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  rw [eLpNorm_one_eq_lintegral_eNorm m] at b
  have := a.trans (b.trans h)
  rw [Real.eNorm_eq_ofReal_abs] at this
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 this

omit [IsProbabilityMeasure P] in
/-- The mean does not depend on the site and on the copy of the input. -/
theorem mean_site (e : Evolution P K V) (oc : OutputContinuous P (stepsOf K) V)
    (hB : LineBrownian Q V B) (hB' : LineBrownian Q' V B') {h : ℝ} (hh : 0 < h) (p x : ℝ) :
    ∫ q, current K B h p x q ∂P.prod Q = ∫ q, current K B' h p 0 q ∂P.prod Q' := by
  have mk := Supply.steps_meas e h
  have ck (ω : Ω) := Supply.steps_cont e hh ω
  have cs (ω : Ω) : Continuous (uncurry (shiftK x (stepsOf K h ω))) :=
    (ck ω).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + x, p.2 + x))
  have hs := Supply.line_shift hB x
  have ms : Measurable fun ω => shiftK x (stepsOf K h ω) :=
    measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b =>
      (measurable_pi_apply (b + x)).comp ((measurable_pi_apply (a + x)).comp mk)
  have mG : Measurable fun z => out z 0 := (measurable_pi_apply 0).comp out_meas
  have law := pair_law e hB hB' h p x
  have i1 := integral_map (μ := P.prod Q) (ms.prodMap (drift_meas hs fun z => p * z)).aemeasurable
    mG.aestronglyMeasurable
  have i2 := integral_map (μ := P.prod Q') (mk.prodMap (drift_meas hB' fun z => p * z)).aemeasurable
    mG.aestronglyMeasurable
  rw [law, i2] at i1
  refine Eq.trans ?_ (i1.symm.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [oc S Q B hB _ _ (lip_line p) h hh] with q hq
    change _ = out (shiftK x (stepsOf K h q.1), fun z => B q.2 (z + x) - B q.2 x + p * z) 0
    have f1 : forward (shiftK x (stepsOf K h q.1)) (fun z => B q.2 (z + x) - B q.2 x + p * z) =
        out (shiftK x (stepsOf K h q.1), fun z => B q.2 (z + x) - B q.2 x + p * z) :=
      forward_out (cs q.1) ((hs.continuous q.2).add (line_cont p))
    rw [← f1, output_shift p x 0 (hq.1 _), zero_add]
    rfl
  · refine integral_congr_ae (.of_forall fun q => ?_)
    change out (stepsOf K h q.1, fun z => B' q.2 z + p * z) 0 = _
    have f1 : forward (stepsOf K h q.1) (fun z => B' q.2 z + p * z) =
        out (stepsOf K h q.1, fun z => B' q.2 z + p * z) :=
      forward_out (ck q.1) ((hB'.continuous q.2).add (line_cont p))
    rw [← f1]
    simp [current, hB'.pinned]

/-! ### Two successive steps -/

/-- The step of duration h' that starts at the time h. -/
def later (K : Ω → Field) (h h' : ℝ) (ω : Ω) : ℝ → ℝ → ℝ := fun w y => K ω h w (h + h') y

omit [IsProbabilityMeasure P] in
lemma later_meas (e : Evolution P K V) (h h' : ℝ) : Measurable (later K h h') :=
  measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
    measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_pi_iff.1
      (measurable_pi_iff.1 e.measurable h) x) (h + h')) y

omit [IsProbabilityMeasure P] in
lemma later_cont (e : Evolution P K V) (h : ℝ) {h' : ℝ} (hh : 0 < h') (ω : Ω) :
    Continuous (uncurry (later K h h' ω)) := by
  have c : Continuous fun p : ℝ × ℝ => ((h, p.1), (h + h', p.2)) := by fun_prop
  exact (e.continuous ω).comp_continuous c fun _ => by
    change h < h + h'
    linarith

omit [IsProbabilityMeasure P] in
lemma later_law (e : Evolution P K V) (h h' : ℝ) : P.map (later K h h') = P.map (stepsOf K h') := by
  have m : Measurable fun (F : Field) x y => F 0 x h' y :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
      (measurable_pi_apply y).comp ((measurable_pi_apply h').comp
        ((measurable_pi_apply x).comp (measurable_pi_apply 0)))
  have t := ((e.translation h 0).comp m).map_eq
  simp only [Function.comp_def, add_zero, zero_add, add_comm h' h] at t
  exact t

omit [IsProbabilityMeasure P] in
lemma steps_indep (e : Evolution P K V) {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') :
    IndepFun (stepsOf K h) (later K h h') P := by
  have mono : Monotone ![0, h, h + h'] := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · simpa using hh.le
    · simpa using hh'.le
  have i := (e.slabs 2 _ mono).indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have m (s r : ℝ) : Measurable fun (F : Field) x y => F s x r y :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
      (measurable_pi_apply y).comp ((measurable_pi_apply r).comp
        ((measurable_pi_apply x).comp (measurable_pi_apply s)))
  have j := i.comp (m 0 h) (m h (h + h'))
  convert j using 1
  · ext ω x y
    simp [slab, stepsOf, step]
  · ext ω x y
    simp [slab, later]

/-- **The mean current is additive in time.** -/
theorem mean_add (e : Evolution P K V) (t : StepTail P (stepsOf K) V)
    (oc : OutputContinuous P (stepsOf K) V) (kept : DriftKept P K V) (hB : LineBrownian Q V B)
    (p : ℝ) {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') :
    ∫ q, current K B (h + h') p 0 q ∂P.prod Q =
      ∫ q, current K B h p 0 q ∂P.prod Q + ∫ q, current K B h' p 0 q ∂P.prod Q := by
  have hs : 0 < h + h' := by positivity
  let Φ : (ℝ → ℝ → ℝ) × S → ℝ → ℝ := fun z y =>
    out (z.1, fun x => B z.2 x + p * x) y - out (z.1, fun x => B z.2 x + p * x) 0
  have mo : Measurable fun z : (ℝ → ℝ → ℝ) × S => out (z.1, fun x => B z.2 x + p * x) :=
    out_meas.comp (measurable_fst.prodMk ((drift_meas hB _).comp measurable_snd))
  have mΦ : Measurable Φ := measurable_pi_iff.2 fun y =>
    ((measurable_pi_apply y).comp mo).sub ((measurable_pi_apply 0).comp mo)
  have f1 (q : Ω × S) : forward (stepsOf K h q.1) (fun x => B q.2 x + p * x) =
      out (stepsOf K h q.1, fun x => B q.2 x + p * x) :=
    forward_out (Supply.steps_cont e hh q.1) ((hB.continuous q.2).add (line_cont p))
  -- the current of the second step
  let R (q : Ω × S) : ℝ := out (later K h h' q.1, Φ (stepsOf K h q.1, q.2)) 0
  have split : ∀ᵐ q ∂P.prod Q, R q = current K B (h + h') p 0 q - current K B h p 0 q := by
    have co := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).ae
      (e.composition 0 h (h + h') hh (by linarith))
    filter_upwards [co, oc S Q B hB _ _ (lip_line p) h hh, oc S Q B hB _ _ (lip_line p) _ hs]
      with q c o₁ o₃
    have k := forward_comp (k₁ := stepsOf K h q.1) (k₂ := later K h h' q.1)
      (k₃ := stepsOf K (h + h') q.1) c o₁.1 o₃.1
      (forward (stepsOf K h q.1) (fun x => B q.2 x + p * x) 0) 0
    have f2 : forward (later K h h' q.1) (fun w => forward (stepsOf K h q.1)
          (fun x => B q.2 x + p * x) w - forward (stepsOf K h q.1) (fun x => B q.2 x + p * x) 0) =
        out (later K h h' q.1, fun w => forward (stepsOf K h q.1) (fun x => B q.2 x + p * x) w -
          forward (stepsOf K h q.1) (fun x => B q.2 x + p * x) 0) :=
      forward_out (later_cont e h hh' q.1) (o₁.2.sub continuous_const)
    have f3 : (fun w => forward (stepsOf K h q.1) (fun x => B q.2 x + p * x) w -
        forward (stepsOf K h q.1) (fun x => B q.2 x + p * x) 0) = Φ (stepsOf K h q.1, q.2) := by
      rw [f1 q]
    rw [f2, f3] at k
    simp only [current, R, k]
    ring
  have law : (P.prod Q).map (fun q => (later K h h' q.1, Φ (stepsOf K h q.1, q.2))) =
      (P.prod Q).map (Prod.map (stepsOf K h') fun s z => B s z + p * z) := by
    rw [map_indep (later_meas e h h') (Supply.steps_meas e h) mΦ (steps_indep e hh hh'),
      later_law e, ← Measure.map_prod_map P Q (Supply.steps_meas e h') (drift_meas hB _)]
    congr 1
    refine Eq.trans ?_ (kept h p hh S Q B hB).map_eq
    congr 1
    ext q y
    exact (congrArg (fun F : ℝ → ℝ => F y - F 0) (f1 q)).symm
  have mG : Measurable fun z => out z 0 := (measurable_pi_apply 0).comp out_meas
  have i1 := integral_map (μ := P.prod Q)
    (f := fun z => out z 0) (((later_meas e h h').comp measurable_fst).prodMk
      (mΦ.comp (((Supply.steps_meas e h).comp measurable_fst).prodMk measurable_snd))).aemeasurable
    mG.aestronglyMeasurable
  have i2 := integral_map (μ := P.prod Q)
    ((Supply.steps_meas e h').prodMap (drift_meas hB fun z => p * z)).aemeasurable
    mG.aestronglyMeasurable
  have second : ∫ q, R q ∂P.prod Q = ∫ q, current K B h' p 0 q ∂P.prod Q := by
    refine i1.symm.trans ?_
    change ∫ z, out z 0 ∂(P.prod Q).map (fun q => (later K h h' q.1, Φ (stepsOf K h q.1, q.2))) = _
    rw [law, i2]
    refine integral_congr_ae (.of_forall fun q => ?_)
    change out (stepsOf K h' q.1, fun z => B q.2 z + p * z) 0 = _
    have f4 : forward (stepsOf K h' q.1) (fun z => B q.2 z + p * z) =
        out (stepsOf K h' q.1, fun z => B q.2 z + p * z) :=
      forward_out (Supply.steps_cont e hh' q.1) ((hB.continuous q.2).add (line_cont p))
    rw [← f4]
    simp [current, hB.pinned]
  rw [← second, integral_congr_ae split, integral_sub (current_integrable e t hB hs p 0)
    (current_integrable e t hB hh p 0)]
  ring

/-- **The mean current is linear in time.** -/
theorem current_linear (ex : LineExistence) (e : Evolution P K V) (t : StepTail P (stepsOf K) V)
    (oc : OutputContinuous P (stepsOf K) V) (kept : DriftKept P K V) : CurrentLinear P K V := by
  obtain ⟨S₀, i₀, Q₀, B₀, pr, hB₀⟩ := ex V
  let a (h p : ℝ) : ℝ := ∫ q, current K B₀ h p 0 q ∂P.prod Q₀
  have lin (p : ℝ) {h : ℝ} (hh : 0 < h) : a h p = h * a 1 p := by
    obtain ⟨C, hC, H⟩ := current_bound e t |p|
    refine linear_of_additive (f := fun h => a h p) (C := C)
      (fun h h' h0 h1 => mean_add e t oc kept hB₀ p h0 h1) (fun h h0 h1 => ?_) hh
    have le1 : h ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one h0.le h1 (by norm_num)
    refine (mean_le (current_meas e hB₀ h0 p 0) (by positivity) (H S₀ Q₀ B₀ hB₀ h p 0 h0
      (mul_le_of_le_one_right (abs_nonneg p) le1))).trans ?_
    exact mul_le_of_le_one_right hC.le le1
  refine ⟨fun p => a 1 p, ?_, fun h p x hh S _ Q _ B hB =>
    ⟨current_integrable e t hB hh p x, (mean_site e oc hB hB₀ hh p x).trans (lin p hh)⟩⟩
  -- without drift the bound holds at all times
  obtain ⟨C, hC, H⟩ := current_bound e t 0
  have bound (s : ℝ) (hs : 1 ≤ s) : s * |a 1 0| ≤ C := by
    have s0 : 0 < s := by linarith
    have b := mean_le (current_meas e hB₀ (pow_pos s0 3) 0 0) (by positivity)
      (H S₀ Q₀ B₀ hB₀ (s ^ 3) 0 0 (pow_pos s0 3) (by simp))
    have c : (s ^ 3) ^ (1 / 3 : ℝ) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul s0.le]; norm_num
    rw [c] at b
    change |a (s ^ 3) 0| ≤ C * s at b
    rw [lin 0 (pow_pos s0 3), abs_mul, abs_of_pos (pow_pos s0 3)] at b
    have d : s ^ 2 * |a 1 0| ≤ C := by
      refine le_of_mul_le_mul_right ?_ s0
      linarith
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hs two_ne_zero) (abs_nonneg _)).trans d
  by_contra ne
  have gap : 0 < |a 1 0| := abs_pos.2 ne
  have := bound (1 + C / |a 1 0|) (by have : 0 ≤ C / |a 1 0| := by positivity
                                      linarith)
  rw [add_mul, one_mul, div_mul_cancel₀ _ gap.ne'] at this
  linarith

end TetrominoDeposition.Goe.Drift
