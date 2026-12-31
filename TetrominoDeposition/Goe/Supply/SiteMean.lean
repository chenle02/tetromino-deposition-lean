/-
Le Chen. T:goe-flat: the mean current at every site, from the mean current at zero
and the invariance of the field under translation of space. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.DriftTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Supply

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : Ω → Field} {B : S → ℝ → ℝ} {V : ℝ≥0}

/-! ### The steps of an evolution -/

lemma steps_meas (e : Evolution P K V) (h : ℝ) : Measurable (stepsOf K h) :=
  measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
    measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_pi_iff.1
      (measurable_pi_iff.1 e.measurable 0) x) h) y

lemma steps_cont (e : Evolution P K V) {h : ℝ} (hh : 0 < h) (ω : Ω) :
    Continuous (uncurry (stepsOf K h ω)) := by
  have c : Continuous fun p : ℝ × ℝ => (((0 : ℝ), p.1), (h, p.2)) := by fun_prop
  exact (e.continuous ω).comp_continuous c fun _ => hh

lemma steps_shift (e : Evolution P K V) (h b : ℝ) :
    IdentDistrib (fun ω x y => stepsOf K h ω (x + b) (y + b)) (stepsOf K h) P P := by
  have m : Measurable fun (F : Field) x y => F 0 x h y :=
    measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
      (measurable_pi_apply y).comp ((measurable_pi_apply h).comp
        ((measurable_pi_apply x).comp (measurable_pi_apply 0)))
  have t := (e.translation 0 b).comp m
  simp only [Function.comp_def, add_zero] at t
  exact t

/-! ### The input seen from another site -/

lemma line_shift (hB : LineBrownian Q V B) (b : ℝ) :
    LineBrownian Q V fun s z => B s (z + b) - B s b where
  measurable := measurable_pi_iff.2 fun z =>
    ((measurable_pi_apply (z + b)).comp hB.measurable).sub
      ((measurable_pi_apply b).comp hB.measurable)
  continuous s := ((hB.continuous s).comp (by fun_prop)).sub continuous_const
  pinned s := by simp
  independent n t ht := by
    have := hB.independent n (fun i => t i + b) fun i j hij => by
      simpa using ht hij
    convert this using 2 with i
    ext s
    simp
  gaussian x y hxy := by
    have := hB.gaussian (x + b) (y + b) (by linarith)
    simpa using this

/-! ### The output on countably many sites -/

/-- A supremum of a continuous function is one over a dense family, also without a bound. -/
lemma dense_sup {X ι : Type*} [TopologicalSpace X] [Nonempty X] [Nonempty ι] {f : X → ℝ}
    (c : Continuous f) {d : ι → X} (hd : DenseRange d) : ⨆ x, f x = ⨆ i, f (d i) := by
  have bd : BddAbove (range f) ↔ BddAbove (range fun i => f (d i)) := by
    constructor
    · exact fun h => h.mono (by rintro _ ⟨i, rfl⟩; exact ⟨d i, rfl⟩)
    · rintro ⟨M, hM⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact hd.induction_on (p := fun x => f x ≤ M) x (isClosed_le c continuous_const)
        fun i => hM ⟨i, rfl⟩
  by_cases h : BddAbove (range f)
  · refine le_antisymm (ciSup_le fun x => ?_) (ciSup_le fun i => le_ciSup h (d i))
    exact hd.induction_on (p := fun x => f x ≤ ⨆ i, f (d i)) x
      (isClosed_le c continuous_const) fun i => le_ciSup (bd.1 h) i
  · rw [Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove fun c => h (bd.2 c)]

lemma input_cont {k : ℝ → ℝ → ℝ} {H : ℝ → ℝ} (hk : Continuous (uncurry k)) (hH : Continuous H)
    (y : ℝ) : Continuous fun x => H x + k x y :=
  hH.add (hk.comp (continuous_id.prodMk continuous_const))

lemma forward_rat {k : ℝ → ℝ → ℝ} {H : ℝ → ℝ} (hk : Continuous (uncurry k)) (hH : Continuous H)
    (y : ℝ) : forward k H y = ⨆ q : ℚ, H q + k q y :=
  dense_sup (input_cont hk hH y) Rat.denseRange_cast

/-- The output on any window that is not empty is measurable in the kernel and the input. -/
lemma window_meas {α : Type*} [MeasurableSpace α] {k : α → ℝ → ℝ → ℝ} {H : α → ℝ → ℝ}
    (mk : Measurable k) (ck : ∀ a, Continuous (uncurry (k a))) (mH : Measurable H)
    (cH : ∀ a, Continuous (H a)) {W : Set ℝ} (hW : W.Nonempty) (y : ℝ) :
    Measurable fun a => windowOutput (k a) W (H a) y := by
  have := hW.to_subtype
  have e : (fun a => windowOutput (k a) W (H a) y) = fun a => ⨆ n : ℕ,
      (H a (TopologicalSpace.denseSeq W n) + k a (TopologicalSpace.denseSeq W n) y) :=
    funext fun a => dense_sup ((input_cont (ck a) (cH a) y).comp continuous_subtypeVal)
      (TopologicalSpace.denseRange_denseSeq W)
  rw [e]
  exact Measurable.iSup fun n => ((measurable_pi_apply _).comp mH).add
    ((measurable_pi_apply y).comp ((measurable_pi_apply _).comp mk))

/-- **The mean current at every site.** -/
theorem site_mean [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (e : Evolution P K V) {m : ℝ}
    (mean : MeanCurrent P K V m) (out : OutputContinuous P (stepsOf K) V)
    (hB : LineBrownian Q V B) {h : ℝ} (hh : 0 < h) (θ x : ℝ) :
    ∫ p : Ω × S, (forward (stepsOf K h p.1) (fun z => B p.2 z + θ * z) x -
      (B p.2 x + θ * x)) ∂P.prod Q = h * m * θ ^ 2 := by
  let F : S → ℝ → ℝ := fun s z => B s (z + x) - B s x + θ * z
  have hB' := line_shift hB x
  have cF (s : S) : Continuous (F s) := (hB'.continuous s).add (by fun_prop)
  have mF : Measurable F := measurable_pi_iff.2 fun z =>
    ((measurable_pi_apply z).comp hB'.measurable).add_const _
  let sh : Ω → ℝ → ℝ → ℝ := fun ω a b => stepsOf K h ω (a + x) (b + x)
  have ms : Measurable sh := measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b =>
    (measurable_pi_apply (b + x)).comp ((measurable_pi_apply (a + x)).comp (steps_meas e h))
  have cs (ω : Ω) : Continuous (uncurry (sh ω)) :=
    (steps_cont e hh ω).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + x, p.2 + x))
  let G : (ℝ → ℝ → ℝ) × (ℝ → ℝ) → ℝ := fun p => ⨆ q : ℚ, p.2 q + p.1 q 0
  have mG : Measurable G := Measurable.iSup fun q =>
    ((measurable_pi_apply (q : ℝ)).comp measurable_snd).add
      ((measurable_pi_apply (0 : ℝ)).comp ((measurable_pi_apply (q : ℝ)).comp measurable_fst))
  have m1 : Measurable (Prod.map sh F) := ms.prodMap mF
  have m2 : Measurable (Prod.map (stepsOf K h) F) := (steps_meas e h).prodMap mF
  have law : (P.prod Q).map (Prod.map sh F) = (P.prod Q).map (Prod.map (stepsOf K h) F) := by
    rw [← Measure.map_prod_map P Q ms mF, ← Measure.map_prod_map P Q (steps_meas e h) mF]
    congr 1
    exact (steps_shift e h x).map_eq
  have ae : ∀ᵐ p : Ω × S ∂P.prod Q, forward (stepsOf K h p.1) (fun z => B p.2 z + θ * z) x -
      (B p.2 x + θ * x) = G (Prod.map sh F p) := by
    filter_upwards [out S Q B hB ‖θ‖₊ (fun z => θ * z) (LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]; rfl) h hh] with p hp
    change _ = ⨆ q : ℚ, F p.2 q + sh p.1 q 0
    rw [← forward_rat (cs p.1) (cF p.2) 0]
    unfold forward
    rw [sub_eq_add_neg]
    refine ((OrderIso.addRight (-(B p.2 x + θ * x))).map_ciSup (hp.1 x)).trans ?_
    rw [← (Equiv.addRight x).iSup_comp]
    refine iSup_congr fun z => ?_
    simp only [Equiv.coe_addRight, OrderIso.addRight_apply, F, sh, zero_add]
    ring
  rw [integral_congr_ae ae, ← integral_map (φ := Prod.map sh F) m1.aemeasurable
    mG.aestronglyMeasurable, law, integral_map m2.aemeasurable mG.aestronglyMeasurable]
  rw [← (mean h θ hh S Q _ hB').2]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change (⨆ q : ℚ, F p.2 q + stepsOf K h p.1 q 0) = _
  rw [← forward_rat (steps_cont e hh p.1) (cF p.2) 0]
  rfl

end TetrominoDeposition.Goe.Supply
