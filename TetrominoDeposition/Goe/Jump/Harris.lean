/-
Le Chen. Opposite monotone functions of independent real variables have nonpositive
covariance. So for the two-sided motion seen from a site b, an upper barrier and a lower
barrier are negatively correlated. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Brownian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Goe.Jump

/-- Opposite monotone functions with values in [0,1] have nonpositive covariance. -/
def Opposed {X : Type*} [Preorder X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ f g : X → ℝ, Measurable f → Measurable g → Antitone f → Monotone g →
    (∀ x, f x ∈ Icc (0 : ℝ) 1) → (∀ x, g x ∈ Icc (0 : ℝ) 1) →
    ∫ x, f x * g x ∂μ ≤ (∫ x, f x ∂μ) * ∫ x, g x ∂μ

lemma unit_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (mf : Measurable f) (bf : ∀ x, f x ∈ Icc (0 : ℝ) 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' mf.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (bf x).1]; exact (bf x).2)

lemma unit_mul {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans (one_mul 1).le⟩

/-- One real variable. -/
theorem opposed_real (μ : Measure ℝ) [IsProbabilityMeasure μ] : Opposed μ := by
  intro f g mf mg hf hg bf bg
  have If := unit_integrable (μ := μ) mf bf
  have Ig := unit_integrable (μ := μ) mg bg
  have Ifg : Integrable (fun x => f x * g x) μ :=
    unit_integrable (mf.mul mg) fun x => unit_mul (bf x) (bg x)
  have one (x : ℝ) : f x * g x + ∫ y, f y * g y ∂μ ≤
      f x * ∫ y, g y ∂μ + g x * ∫ y, f y ∂μ := by
    have h : ∫ y, (f x * g x + f y * g y) ∂μ ≤ ∫ y, (f x * g y + g x * f y) ∂μ := by
      refine integral_mono ((integrable_const _).add Ifg)
        ((Ig.const_mul _).add (If.const_mul _)) fun y => ?_
      dsimp only
      rcases le_total x y with h | h
      · nlinarith [hf h, hg h, mul_nonneg (sub_nonneg.2 (hf h)) (sub_nonneg.2 (hg h))]
      · nlinarith [hf h, hg h, mul_nonneg (sub_nonneg.2 (hf h)) (sub_nonneg.2 (hg h))]
    rw [integral_add (integrable_const _) Ifg, integral_add (Ig.const_mul _) (If.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at h
    exact h
  have this : ∫ x, (f x * g x + ∫ y, f y * g y ∂μ) ∂μ ≤
      ∫ x, (f x * ∫ y, g y ∂μ + g x * ∫ y, f y ∂μ) ∂μ :=
    integral_mono (Ifg.add (integrable_const _)) ((If.mul_const _).add (Ig.mul_const _)) one
  rw [integral_add Ifg (integrable_const _), integral_add (If.mul_const _) (Ig.mul_const _),
    integral_mul_const, integral_mul_const] at this
  simp only [integral_const, probReal_univ, one_smul] at this
  linarith

/-- The product of two laws. -/
theorem opposed_prod {X Y : Type*} [Preorder X] [Preorder Y] [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Opposed μ) (hν : Opposed ν) : Opposed (μ.prod ν) := by
  intro f g mf mg hf hg bf bg
  have If := unit_integrable (μ := μ.prod ν) mf bf
  have Ig := unit_integrable (μ := μ.prod ν) mg bg
  have Ifg : Integrable (fun x => f x * g x) (μ.prod ν) :=
    unit_integrable (mf.mul mg) fun x => unit_mul (bf x) (bg x)
  have sec {f : X × Y → ℝ} (mf : Measurable f) (bf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : X) :
      Integrable (fun y => f (x, y)) ν :=
    unit_integrable (mf.comp (measurable_const.prodMk measurable_id)) fun _ => bf _
  have mI {f : X × Y → ℝ} (mf : Measurable f) : Measurable fun x => ∫ y, f (x, y) ∂ν :=
    mf.stronglyMeasurable.integral_prod_right'.measurable
  have bI {f : X × Y → ℝ} (mf : Measurable f) (bf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : X) :
      ∫ y, f (x, y) ∂ν ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun _ => (bf _).1, ?_⟩
    simpa using integral_mono (sec mf bf x) (integrable_const (1 : ℝ)) fun y => (bf (x, y)).2
  rw [integral_prod _ Ifg, integral_prod _ If, integral_prod _ Ig]
  refine le_trans (integral_mono Ifg.integral_prod_left
    (unit_integrable ((mI mf).mul (mI mg)) fun x => unit_mul (bI mf bf x) (bI mg bg x))
    fun x => ?_) (hμ _ _ (mI mf) (mI mg) (fun x x' h => ?_) (fun x x' h => ?_) (bI mf bf)
      (bI mg bg))
  · exact hν _ _ (mf.comp (measurable_const.prodMk measurable_id))
      (mg.comp (measurable_const.prodMk measurable_id)) (fun _ _ h => hf ⟨le_rfl, h⟩)
      (fun _ _ h => hg ⟨le_rfl, h⟩) (fun _ => bf _) fun _ => bg _
  · exact integral_mono (sec mf bf x') (sec mf bf x) fun y => hf ⟨h, le_rfl⟩
  · exact integral_mono (sec mg bg x) (sec mg bg x') fun y => hg ⟨h, le_rfl⟩

/-- A monotone image. -/
theorem opposed_map {X Y : Type*} [Preorder X] [Preorder Y] [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} (hμ : Opposed μ) {T : X → Y} (mT : Measurable T)
    (hT : Monotone T) : Opposed (μ.map T) := by
  intro f g mf mg hf hg bf bg
  have mfg : Measurable fun x => f x * g x := mf.mul mg
  rw [integral_map mT.aemeasurable mfg.aestronglyMeasurable,
    integral_map mT.aemeasurable mf.aestronglyMeasurable,
    integral_map mT.aemeasurable mg.aestronglyMeasurable]
  exact hμ _ _ (mf.comp mT) (mg.comp mT) (hf.comp_monotone hT) (hg.comp hT) (fun _ => bf _)
    fun _ => bg _

/-- Finitely many independent variables. -/
theorem opposed_pi : ∀ {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)],
    Opposed (Measure.pi μ) := by
  intro n
  induction n with
  | zero =>
    intro μ _ f g mf mg hf hg bf bg
    have c (f : (Fin 0 → ℝ) → ℝ) : f = fun _ => f default := by
      ext x; exact congrArg f (Subsingleton.elim _ _)
    rw [c f, c g]
    simp
  | succ n ih =>
    intro μ _
    have e := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← e.map_eq]
    refine opposed_map (opposed_prod (opposed_real _) (ih _)) e.measurable fun p q h => ?_
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.1
    · exact h.2 j

/-- Finite families of independent variables. -/
theorem opposed_family {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (mX : ∀ i, Measurable (X i)) (h : iIndepFun X P) :
    Opposed (P.map fun ω i => X i ω) := by
  classical
  let e := Fintype.equivFin ι
  have h' : iIndepFun (fun j => X (e.symm j)) P := h.precomp e.symm.injective
  have l := (iIndepFun_iff_map_fun_eq_pi_map fun j => (mX (e.symm j)).aemeasurable).1 h'
  have p (j : Fin (Fintype.card ι)) : IsProbabilityMeasure (P.map (X (e.symm j))) := inferInstance
  have o := opposed_pi fun j => P.map (X (e.symm j))
  rw [← l] at o
  have m1 : Measurable fun ω j => X (e.symm j) ω := measurable_pi_iff.2 fun j => mX _
  have mT : Measurable fun (f : Fin (Fintype.card ι) → ℝ) i => f (e i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have := opposed_map o mT fun f g h i => h (e i)
  rw [Measure.map_map mT m1] at this
  simpa [comp_def] using this

end TetrominoDeposition.Goe.Jump
