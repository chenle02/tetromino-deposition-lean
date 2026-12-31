/-
Le Chen. For L:goe-stationary: two-sided Brownian motion of any rate exists as a law on the
continuous functions, and its values at the points i/s, times √s, are a Gaussian walk with
steps N(0,V). Book, Chapter 18. The motion is constructed from two half-line motions.
-/
module

public import TetrominoDeposition.Goe.StationaryTarget
import TetrominoDeposition.Mix.BrownianExists

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Goe.Scaling

open Graphical

lemma measurable_value (x : ℝ) : Measurable fun f : C(ℝ, ℝ) => f x :=
  ContinuousMap.measurable_eval x

lemma measurable_change (x y : ℝ) : Measurable fun f : C(ℝ, ℝ) => f y - f x :=
  (measurable_value y).sub (measurable_value x)

/-- A continuous process with the increments of the motion has the law of the motion. -/
lemma brownianLaw_of_process {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {V : ℝ≥0} {B : S → ℝ → ℝ} (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (h0 : ∀ ω, B ω 0 = 0)
    (hi : HasIndepIncrements (fun (x : ℝ) ω => B ω x) P)
    (hg : ∀ x y : ℝ, x ≤ y →
      HasLaw (fun ω => B ω y - B ω x) (gaussianReal 0 (V * (y - x).toNNReal)) P) :
    BrownianLaw V (P.map fun ω => (⟨B ω, hc ω⟩ : C(ℝ, ℝ))) := by
  have hB : Measurable fun ω => (⟨B ω, hc ω⟩ : C(ℝ, ℝ)) :=
    ContinuousMap.measurable_iff_eval.2 fun x => (measurable_pi_apply x).comp hm
  refine ⟨?_, fun n t ht => ?_, fun x y hxy => ⟨(measurable_change x y).aemeasurable, ?_⟩⟩
  · rw [ae_map_iff hB.aemeasurable (measurableSet_eq_fun (measurable_value 0) measurable_const)]
    exact .of_forall h0
  · have h := (iIndepFun_iff_map_fun_eq_pi_map
      fun i : Fin n => (hg _ _ (ht i.castSucc_le_succ)).aemeasurable).1 (hi n t ht)
    refine (iIndepFun_iff_map_fun_eq_pi_map
      fun i : Fin n => (measurable_change (t i.castSucc) (t i.succ)).aemeasurable).2 ?_
    rw [Measure.map_map (Measurable.of_eval fun i => measurable_change _ _) hB]
    refine h.trans (congrArg Measure.pi (funext fun i => ?_))
    rw [Measure.map_map (measurable_change _ _) hB]
    rfl
  · rw [Measure.map_map (measurable_change x y) hB]
    exact (hg x y hxy).map_eq

/-- Two independent families, each of independent variables: the pairs are independent. -/
lemma paired_indep {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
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

/-- Two-sided Brownian motion of rate V exists. -/
theorem brownianLaw_exists (V : ℝ≥0) :
    ∃ (β : Measure C(ℝ, ℝ)) (_ : IsProbabilityMeasure β), BrownianLaw V β := by
  obtain ⟨S, _, P, _, W, mW, cW, hW⟩ := Mix.exists_brownian.{0}
  have mv (t : ℝ≥0) : Measurable fun s => W s t := (measurable_pi_apply t).comp mW
  let B : S × S → ℝ → ℝ := fun q x => √V * (W q.1 x.toNNReal - W q.2 (-x).toNNReal)
  -- the increment is a sum over the two sides
  have inc (q : S × S) (x y : ℝ) : B q y - B q x = √V * ((W q.1 y.toNNReal - W q.1 x.toNNReal) +
      (W q.2 (-x).toNNReal - W q.2 (-y).toNNReal)) := by simp only [B]; ring
  have cB (q : S × S) : Continuous (B q) :=
    continuous_const.mul (((cW q.1).1.comp continuous_real_toNNReal).sub
      ((cW q.2).1.comp (continuous_real_toNNReal.comp continuous_neg)))
  have mB : Measurable B := measurable_pi_iff.2 fun x => (((mv _).comp measurable_fst).sub
    ((mv _).comp measurable_snd)).const_mul _
  have mC : Measurable fun q => (⟨B q, cB q⟩ : C(ℝ, ℝ)) :=
    ContinuousMap.measurable_iff_eval.2 fun x => (measurable_pi_apply x).comp mB
  refine ⟨(P.prod P).map _, (Measure.isProbabilityMeasure_map_iff mC.aemeasurable).2 inferInstance,
    brownianLaw_of_process mB cB (fun q => by simp [B, (cW q.1).2, (cW q.2).2]) ?_ ?_⟩
  · intro n t ht
    have a := hW.hasIndepIncrements n (fun i => (t i).toNNReal) fun i j h =>
      Real.toNNReal_le_toNNReal (ht h)
    have b := (hW.hasIndepIncrements n (fun i => (-t i.rev).toNNReal) fun i j h =>
      Real.toNNReal_le_toNNReal (neg_le_neg (ht (Fin.rev_le_rev.2 h)))).precomp Fin.rev_injective
    have := (paired_indep (fun i => (mv _).sub (mv _)) (fun i => (mv _).sub (mv _)) a b).comp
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

/-! ### The walk at the points of a grid -/

/-- The values of a path at i/s, times √s. -/
def gridWalk (s : ℝ) (f : C(ℝ, ℝ)) : Profile ℝ := fun i => √s * f (i / s)

lemma gridWalk_measurable (s : ℝ) : Measurable (gridWalk s) :=
  measurable_pi_iff.2 fun _ => (measurable_value _).const_mul _

theorem gridWalk_walk {V : ℝ≥0} {β : Measure C(ℝ, ℝ)} [IsProbabilityMeasure β]
    (h : BrownianLaw V β) {s : ℝ} (hs : 0 < s) : Gaussian.Walk (β.map (gridWalk s)) V := by
  have m := gridWalk_measurable s
  have ms (i : ℤ) : Measurable fun X : Profile ℝ => X (i + 1) - X i :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have mono : Monotone fun i : ℤ => (i : ℝ) / s := fun i j hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_right this hs.le
  -- independence of the steps of the path
  have ind : iIndepFun (fun (i : ℤ) (f : C(ℝ, ℝ)) =>
      f (((i + 1 : ℤ) : ℝ) / s) - f ((i : ℝ) / s)) β := by
    refine iIndepFun_iff_finset.2 fun I => ?_
    obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ i ∈ I, -(K : ℤ) ≤ i := by
      obtain ⟨b, hb⟩ := I.bddBelow
      exact ⟨b.natAbs, fun i hi => by have := hb hi; omega⟩
    have a := h.independent.nat (t := fun k : ℕ => (((k : ℤ) - K : ℤ) : ℝ) / s)
      fun k l hkl => mono (by omega)
    have inj : Function.Injective fun i : I => ((i : ℤ) + K).toNat := fun i j hij => by
      have := hK i i.2
      have := hK j j.2
      refine Subtype.ext ?_
      simp only at hij
      omega
    have b := a.precomp inj
    refine b.congr fun i => .of_forall fun f => ?_
    have h1 := hK i i.2
    have e1 : (((((i : ℤ) + K).toNat : ℕ) : ℤ) - K : ℤ) = i := by omega
    have e2 : ((((((i : ℤ) + K).toNat + 1 : ℕ)) : ℤ) - K : ℤ) = (i : ℤ) + 1 := by omega
    simp only [Finset.restrict, e1, e2]
  refine ⟨?_, ?_, fun i => ⟨(ms i).aemeasurable, ?_⟩⟩
  · rw [ae_map_iff m.aemeasurable (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    exact h.pinned.mono fun f hf => by simp [gridWalk, hf]
  · have c := ind.comp (fun _ z => √s * z) fun _ => measurable_const_mul _
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at c ⊢
    intro I A hA
    have e (i : ℤ) (hi : i ∈ I) :
        β.map (gridWalk s) ((fun X : Profile ℝ => X (i + 1) - X i) ⁻¹' A i) =
          β ((fun f : C(ℝ, ℝ) => √s * (f (((i + 1 : ℤ) : ℝ) / s) -
            f ((i : ℝ) / s))) ⁻¹' A i) := by
      rw [Measure.map_apply m (ms i (hA i hi)), ← preimage_comp]
      congr 2
      funext f
      simp [gridWalk, mul_sub]
    rw [Finset.prod_congr rfl e, Measure.map_apply m
      (Finset.measurableSet_biInter _ fun i hi => ms i (hA i hi))]
    refine Eq.trans (congrArg β ?_) (c I hA)
    ext f
    simp [gridWalk, mul_sub]
  · have hle : (i : ℝ) / s ≤ ((i + 1 : ℤ) : ℝ) / s := mono (by omega)
    have g := h.gaussian _ _ hle
    rw [Measure.map_map (ms i) m]
    have e : (fun X : Profile ℝ => X (i + 1) - X i) ∘ gridWalk s =
        (√s * ·) ∘ fun f : C(ℝ, ℝ) => f (((i + 1 : ℤ) : ℝ) / s) - f ((i : ℝ) / s) := by
      funext f
      simp [gridWalk, mul_sub]
    rw [e, ← Measure.map_map (measurable_const_mul _) (measurable_change _ _), g.map_eq,
      gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    have w : ((i : ℝ) + 1) / s - (i : ℝ) / s = 1 / s := by ring
    push_cast
    rw [w, Real.sq_sqrt hs.le, Real.coe_toNNReal _ (by positivity)]
    field_simp

end TetrominoDeposition.Goe.Scaling
