/-
Le Chen. T:goe-flat, unit U8, second part: two independent steps of one evolution, of
durations a and b, have together the law of its step of duration a + b. The statement is for
the whole output function, jointly with the input space, from a Brownian profile with a random
level. Book, Chapter 18 (the telescope uses the semigroup property of the actions).
-/
module

public import TetrominoDeposition.Goe.EqualLevel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Equal

/-- The maximum over the middle site can be taken last. -/
lemma full_compose {k₁ k₂ k₃ : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {y : ℝ}
    (g : ∀ x, IsGreatest (range fun w => k₁ x w + k₂ w y) (k₃ x y))
    (b₁ : ∀ w, BddAbove (range fun x => H x + k₁ x w))
    (b₃ : BddAbove (range fun x => H x + k₃ x y)) :
    fullOutput k₂ (fullOutput k₁ H) y = fullOutput k₃ H y := by
  have up (w : ℝ) : fullOutput k₁ H w + k₂ w y ≤ fullOutput k₃ H y := by
    rw [← le_sub_iff_add_le]
    refine ciSup_le fun x => ?_
    have h1 := (g x).2 ⟨w, rfl⟩
    have h2 : H x + k₃ x y ≤ fullOutput k₃ H y := le_ciSup b₃ x
    simp only at h1
    linarith
  refine le_antisymm (ciSup_le up) (ciSup_le fun x => ?_)
  obtain ⟨w, hw⟩ := (g x).1
  have h1 : H x + k₁ x w ≤ fullOutput k₁ H w := le_ciSup (b₁ w) x
  have h2 : fullOutput k₁ H w + k₂ w y ≤ fullOutput k₂ (fullOutput k₁ H) y :=
    le_ciSup (f := fun w => fullOutput k₁ H w + k₂ w y)
      ⟨_, by rintro _ ⟨w, rfl⟩; exact up w⟩ w
  simp only at hw
  linarith

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} {μ : Measure X}
  [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {K : Ω → Field} {R : X → ℝ → ℝ}

/-- The step from time a to time a + b, as a function of the two sites. -/
def later (a b : ℝ) (K : Field) : ℝ → ℝ → ℝ := fun x y => K a x (a + b) y

lemma step_meas (a : ℝ) : Measurable (step a) :=
  measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
    (measurable_pi_apply y).comp ((measurable_pi_apply a).comp ((measurable_pi_apply x).comp
      (measurable_pi_apply 0)))

lemma later_meas (a b : ℝ) : Measurable (later a b) :=
  measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
    (measurable_pi_apply y).comp ((measurable_pi_apply (a + b)).comp ((measurable_pi_apply x).comp
      (measurable_pi_apply a)))

/-- Two consecutive steps have the law of two independent steps from time zero. -/
lemma two_steps_law (e : Evolution P K 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    P.map (fun ω => (step a (K ω), later a b (K ω))) =
      (P.prod P).map fun p => (step a (K p.1), step b (K p.2)) := by
  have mono : Monotone (![0, a, a + b] : Fin 3 → ℝ) := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · simpa using ha.le
    · simpa using hb.le
  have ind := (e.slabs 2 _ mono).indepFun (show (0 : Fin 2) ≠ 1 by decide)
  have ind' := ind.comp (step_meas a) (later_meas a b)
  have e1 : step a ∘ (fun ω => slab ((![0, a, a + b] : Fin 3 → ℝ) (0 : Fin 2).castSucc)
      ((![0, a, a + b] : Fin 3 → ℝ) (0 : Fin 2).succ) (K ω)) = fun ω => step a (K ω) := by
    funext ω x y
    simp [step, slab]
  have e2 : later a b ∘ (fun ω => slab ((![0, a, a + b] : Fin 3 → ℝ) (1 : Fin 2).castSucc)
      ((![0, a, a + b] : Fin 3 → ℝ) (1 : Fin 2).succ) (K ω)) = fun ω => later a b (K ω) := by
    funext ω x y
    simp [later, slab]
  rw [e1, e2] at ind'
  have m1 : Measurable fun ω => step a (K ω) := (step_meas a).comp e.measurable
  have m2 : Measurable fun ω => later a b (K ω) := (later_meas a b).comp e.measurable
  have m3 : Measurable fun ω => step b (K ω) := (step_meas b).comp e.measurable
  have tr : P.map (fun ω => later a b (K ω)) = P.map fun ω => step b (K ω) := by
    have t := ((e.translation a 0).comp (step_meas b)).map_eq
    refine Eq.trans (congrArg (fun f => P.map f) ?_) t
    funext ω x y
    simp [later, step, add_comm]
  rw [(indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).1 ind', tr,
    Measure.map_prod_map P P m1 m3]
  rfl

/-- The order (late, (early, input)) of the variables becomes ((early, late), input). -/
lemma shuffle : MeasurePreserving (fun q : Ω × (Ω × X) => ((q.2.1, q.1), q.2.2))
    (P.prod (P.prod μ)) ((P.prod P).prod μ) := by
  have a := (measurePreserving_prodAssoc P P μ).symm
  have b := (Measure.measurePreserving_swap (μ := P) (ν := P)).prod (MeasurePreserving.id μ)
  exact b.comp a

/-- **Two steps make one.** -/
theorem compose (e : Evolution P K 2) (sh : Steps P (stepsOf K)) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b ≤ 1) (h : Level μ R) (mR : Measurable R) :
    IdentDistrib
      (fun q : Ω × (Ω × X) => (q.2.2, fullOutput (stepsOf K b q.1)
        (fullOutput (stepsOf K a q.2.1) (R q.2.2))))
      (fun p : Ω × X => (p.2, fullOutput (stepsOf K (a + b) p.1) (R p.2)))
      (P.prod (P.prod μ)) (P.prod μ) := by
  have a1 : a ≤ 1 := by linarith
  have b1 : b ≤ 1 := by linarith
  obtain ⟨S, _, Q, B, _, hB⟩ := Line.lineExistence 2
  have ker := (sh S Q B (twoSidedMotion_iff.2 hB)).kernel
  obtain ⟨la, bda⟩ := h.step sh ha a1
  obtain ⟨-, bdc⟩ := h.step sh (add_pos ha hb) hab
  let M : ((ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) × X → X × (ℝ → ℝ) :=
    fun z => (z.2, out z.1.2 (out z.1.1 (R z.2)))
  have mM : Measurable M := measurable_snd.prodMk (out_meas (measurable_snd.comp measurable_fst)
    (out_meas (measurable_fst.comp measurable_fst) (mR.comp measurable_snd)))
  have m1 : Measurable fun ω => (step a (K ω), later a b (K ω)) :=
    ((step_meas a).comp e.measurable).prodMk ((later_meas a b).comp e.measurable)
  have m2 : Measurable fun p : Ω × Ω => (step a (K p.1), step b (K p.2)) :=
    ((step_meas a).comp (e.measurable.comp measurable_fst)).prodMk
      ((step_meas b).comp (e.measurable.comp measurable_snd))
  have cl (ω : Ω) : Continuous (uncurry (later a b (K ω))) := by
    refine (e.continuous ω).comp_continuous
      (f := fun q : ℝ × ℝ => (((a, q.1), (a + b, q.2)) : (ℝ × ℝ) × ℝ × ℝ)) (by fun_prop) ?_
    intro q
    simpa using hb
  -- the two sides as one measurable function of the kernels
  have eL : (fun q : Ω × (Ω × X) => (q.2.2, fullOutput (stepsOf K b q.1)
      (fullOutput (stepsOf K a q.2.1) (R q.2.2)))) =ᵐ[P.prod (P.prod μ)]
      fun q => M ((step a (K q.2.1), step b (K q.1)), q.2.2) := by
    filter_upwards [ae_snd (P := P) la.cont, ae_snd (P := P) (ae_snd (P := P) h.cont)]
      with q h1 h2
    refine Prod.ext rfl (funext fun y => ?_)
    have i : fullOutput (stepsOf K a q.2.1) (R q.2.2) = out (step a (K q.2.1)) (R q.2.2) :=
      funext fun y => full_eq_out (ker.continuous a ha a1 q.2.1) h2 y
    change fullOutput (stepsOf K b q.1) (fullOutput (stepsOf K a q.2.1) (R q.2.2)) y = _
    rw [full_eq_out (ker.continuous b hb b1 q.1) h1, i]
    rfl
  have eR : (fun p : Ω × X => (p.2, fullOutput (stepsOf K (a + b) p.1) (R p.2)))
      =ᵐ[P.prod μ] fun p => M ((step a (K p.1), later a b (K p.1)), p.2) := by
    have co : ∀ᵐ p ∂P.prod μ, ∀ x y : ℝ, IsGreatest
        (range fun w => K p.1 0 x a w + K p.1 a w (a + b) y) (K p.1 0 x (a + b) y) :=
      Measure.quasiMeasurePreserving_fst.ae (e.composition 0 a (a + b) ha (by linarith))
    filter_upwards [la.cont, ae_snd (P := P) h.cont, bda, bdc, co] with p h1 h2 h3 h4 h5
    refine Prod.ext rfl (funext fun y => ?_)
    have i : fullOutput (stepsOf K a p.1) (R p.2) = out (step a (K p.1)) (R p.2) :=
      funext fun y => full_eq_out (ker.continuous a ha a1 p.1) h2 y
    have j : fullOutput (later a b (K p.1)) (fullOutput (stepsOf K a p.1) (R p.2)) y =
        fullOutput (stepsOf K (a + b) p.1) (R p.2) y :=
      full_compose (fun x => h5 x y) h3 (h4 y)
    change fullOutput (stepsOf K (a + b) p.1) (R p.2) y = _
    rw [← j, full_eq_out (cl p.1) h1, i]
  have mL' : Measurable fun q : Ω × (Ω × X) => M ((step a (K q.2.1), step b (K q.1)), q.2.2) :=
    mM.comp ((m2.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
      (measurable_snd.comp measurable_snd))
  have mR' : Measurable fun p : Ω × X => M ((step a (K p.1), later a b (K p.1)), p.2) :=
    mM.comp ((m1.comp measurable_fst).prodMk measurable_snd)
  refine ⟨mL'.aemeasurable.congr eL.symm, mR'.aemeasurable.congr eR.symm, ?_⟩
  rw [Measure.map_congr eL, Measure.map_congr eR]
  have s1 : (P.prod (P.prod μ)).map
      (fun q => M ((step a (K q.2.1), step b (K q.1)), q.2.2)) =
      (((P.prod P).map fun p => (step a (K p.1), step b (K p.2))).prod μ).map M := by
    have sf := shuffle (P := P) (μ := μ)
    have w := Measure.map_prod_map (P.prod P) μ m2 measurable_id
    rw [Measure.map_id] at w
    rw [w, ← sf.map_eq, Measure.map_map (m2.prodMap measurable_id)
      sf.measurable, Measure.map_map mM ((m2.prodMap measurable_id).comp sf.measurable)]
    rfl
  have s2 : (P.prod μ).map (fun p => M ((step a (K p.1), later a b (K p.1)), p.2)) =
      ((P.map fun ω => (step a (K ω), later a b (K ω))).prod μ).map M := by
    have w := Measure.map_prod_map P μ m1 measurable_id
    rw [Measure.map_id] at w
    rw [w, Measure.map_map mM (m1.prodMap measurable_id)]
    rfl
  rw [s1, s2, two_steps_law e ha hb]

end TetrominoDeposition.Goe.Equal
