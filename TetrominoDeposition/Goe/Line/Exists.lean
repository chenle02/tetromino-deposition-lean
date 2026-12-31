/-
Le Chen. Two-sided Brownian motion exists, proof of Goe.LineExistence: two independent motions
on the half line, one for each side of zero, times the square root of the rate.
-/
module

public import TetrominoDeposition.Goe.BrownianLineTarget
import TetrominoDeposition.Mix.BrownianExists

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Goe.Line

/-- Two independent families, each of independent variables: the pairs are independent. -/
lemma pairs_independent {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {n : ℕ}
    {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ} (mX : ∀ i, Measurable (X i))
    (mY : ∀ i, Measurable (Y i)) (hX : iIndepFun X P) (hY : iIndepFun Y P') :
    iIndepFun (fun i (q : Ω × Ω') => (X i q.1, Y i q.2)) (P.prod P') := by
  have m (i : Fin n) : Measurable fun q : Ω × Ω' => (X i q.1, Y i q.2) :=
    ((mX i).comp measurable_fst).prodMk ((mY i).comp measurable_snd)
  have pX (i : Fin n) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (mX i).aemeasurable).2 inferInstance
  have pY (i : Fin n) : IsProbabilityMeasure (P'.map (Y i)) :=
    (Measure.isProbabilityMeasure_map_iff (mY i).aemeasurable).2 inferInstance
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (m i).aemeasurable]
  have e (i : Fin n) : (P.prod P').map (fun q => (X i q.1, Y i q.2)) =
      (P.map (X i)).prod (P'.map (Y i)) := (Measure.map_prod_map P P' (mX i) (mY i)).symm
  simp only [e]
  have a := (iIndepFun_iff_map_fun_eq_pi_map fun i => (mX i).aemeasurable).1 hX
  have b := (iIndepFun_iff_map_fun_eq_pi_map fun i => (mY i).aemeasurable).1 hY
  have w := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun i => P.map (X i))
    fun i => P'.map (Y i)
  have mX' : Measurable fun ω i => X i ω := measurable_pi_iff.2 mX
  have mY' : Measurable fun ω i => Y i ω := measurable_pi_iff.2 mY
  apply (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).map_measurableEquiv_injective
  rw [w.map_eq, ← a, ← b, Measure.map_prod_map P P' mX' mY',
    Measure.map_map (MeasurableEquiv.measurable _) (measurable_pi_iff.2 m)]
  rfl

/-- **Existence.** -/
theorem lineExistence : LineExistence := by
  intro V
  obtain ⟨S, _, P, _, W, mW, cW, hW⟩ := Mix.exists_brownian.{0}
  have mv (t : ℝ≥0) : Measurable fun s => W s t := (measurable_pi_apply t).comp mW
  let B : S × S → ℝ → ℝ := fun q x => √V * (W q.1 x.toNNReal - W q.2 (-x).toNNReal)
  -- the increment is a sum over the two sides
  have inc (q : S × S) (x y : ℝ) : B q y - B q x = √V * ((W q.1 y.toNNReal - W q.1 x.toNNReal) +
      (W q.2 (-x).toNNReal - W q.2 (-y).toNNReal)) := by simp only [B]; ring
  refine ⟨S × S, inferInstance, P.prod P, B, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · exact measurable_pi_iff.2 fun x => (((mv _).comp measurable_fst).sub
      ((mv _).comp measurable_snd)).const_mul _
  · intro q
    exact continuous_const.mul (((cW q.1).1.comp continuous_real_toNNReal).sub
      ((cW q.2).1.comp (continuous_real_toNNReal.comp continuous_neg)))
  · intro q
    simp [B, (cW q.1).2, (cW q.2).2]
  · intro n t ht
    have a := hW.hasIndepIncrements n (fun i => (t i).toNNReal) fun i j h =>
      Real.toNNReal_le_toNNReal (ht h)
    have b := (hW.hasIndepIncrements n (fun i => (-t i.rev).toNNReal) fun i j h =>
      Real.toNNReal_le_toNNReal (neg_le_neg (ht (Fin.rev_le_rev.2 h)))).precomp Fin.rev_injective
    have := (pairs_independent (fun i => (mv _).sub (mv _)) (fun i => (mv _).sub (mv _)) a b).comp
      (fun _ z => √V * (z.1 + z.2)) fun _ => by fun_prop
    convert this using 2 with i
    ext q
    simp only [inc, Function.comp_apply, Pi.sub_apply, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
  · intro x y h
    have a := hW.hasLaw_sub y.toNNReal x.toNNReal
    have b := hW.hasLaw_sub (-x).toNNReal (-y).toNNReal
    have a' : HasLaw (fun q : S × S => W q.1 y.toNNReal - W q.1 x.toNNReal) _ (P.prod P) :=
      a.comp (measurePreserving_fst (μ := P) (ν := P)).hasLaw
    have b' : HasLaw (fun q : S × S => W q.2 (-x).toNNReal - W q.2 (-y).toNNReal) _ (P.prod P) :=
      b.comp (measurePreserving_snd (μ := P) (ν := P)).hasLaw
    have ind : IndepFun (fun q : S × S => W q.1 y.toNNReal - W q.1 x.toNNReal)
        (fun q : S × S => W q.2 (-x).toNNReal - W q.2 (-y).toNNReal) (P.prod P) :=
      indepFun_prod ((mv _).sub (mv _)) ((mv _).sub (mv _))
    have sum := gaussianReal_add_gaussianReal_of_indepFun ind a' b'
    have e : (fun q => B q y - B q x) = (√V * ·) ∘
        ((fun q : S × S => W q.1 y.toNNReal - W q.1 x.toNNReal) +
          fun q : S × S => W q.2 (-x).toNNReal - W q.2 (-y).toNNReal) := by
      ext q; exact inc q x y
    have m : AEMeasurable ((fun q : S × S => W q.1 y.toNNReal - W q.1 x.toNNReal) +
          fun q : S × S => W q.2 (-x).toNNReal - W q.2 (-y).toNNReal) (P.prod P) :=
      a'.aemeasurable.add b'.aemeasurable
    refine ⟨by rw [e]; exact m.const_mul _, ?_⟩
    rw [e, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) m, sum,
      gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      push_cast
      rw [Real.coe_toNNReal _ (sub_nonneg.2 h)]
      simp only [Real.sq_sqrt V.coe_nonneg, Real.dist_eq, NNReal.val_eq_coe, Real.coe_toNNReal']
      congr 1
      have h1 : max x 0 ≤ max y 0 := max_le_max_right 0 h
      have h2 : max (-y) 0 ≤ max (-x) 0 := max_le_max_right 0 (neg_le_neg h)
      rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 h2)]
      have p (z : ℝ) : max z 0 - max (-z) 0 = z := by
        rcases le_total 0 z with c | c
        · rw [max_eq_left c, max_eq_right (neg_nonpos.2 c), sub_zero]
        · rw [max_eq_right c, max_eq_left (neg_nonneg.2 c)]; ring
      linarith [p x, p y]

end TetrominoDeposition.Goe.Line
