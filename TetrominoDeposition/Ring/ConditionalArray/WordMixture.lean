/-
Le Chen. Averaging the laws of adjacent words over the clock counts. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.Target
public import TetrominoDeposition.Ring.ConditionalReturn.Interval
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.Passages

variable {Ω D E A : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [Countable D]
  [MeasurableSingletonClass D] [MeasurableSpace E] [MeasurableSpace A]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → D} {Z : Ω → E}

private lemma word_average (mx : Measurable X) (mz : Measurable Z) (hi : IndepFun X Z P)
    (f : D → E → A) (mf : ∀ d, Measurable (f d)) {S : Set A} (hs : MeasurableSet S) :
    P ((fun ω => f (X ω) (Z ω)) ⁻¹' S) = ∫⁻ ω, P ((f (X ω) ∘ Z) ⁻¹' S) ∂P := by
  let H := uncurry f ⁻¹' S
  have mu : Measurable (uncurry f) := measurable_from_prod_countable_right mf
  have mh : MeasurableSet H := mu hs
  have ma : Measurable (fun d => (P.map Z) (Prod.mk d ⁻¹' H)) := measurable_of_countable _
  change P ((fun ω => (X ω,Z ω)) ⁻¹' H) = _
  rw [← Measure.map_apply (mx.prodMk mz) mh,
    hi.map_prod_eq_prod_map_map mx.aemeasurable mz.aemeasurable,
    Measure.prod_apply mh,lintegral_map ma mx]
  exact lintegral_congr fun ω => Measure.map_apply mz (mf (X ω) hs)

/-- Given the count data, two blocks are independent and their marginal
laws depend only on their own lengths. Independent lengths suffice. -/
lemma word_mixture (mx : Measurable X) (mz : Measurable Z) (hi : IndepFun X Z P)
    (m n : D → ℕ) (hind : IndepFun (m ∘ X) (n ∘ X) P)
    (f g : D → E → A) (mf : ∀ d, Measurable (f d)) (mg : ∀ d, Measurable (g d))
    (ind : ∀ d, IndepFun (f d ∘ Z) (g d ∘ Z) P) (base : ℕ → Ω → A)
    (lf : ∀ d, IdentDistrib (f d ∘ Z) (base (m d)) P P)
    (lg : ∀ d, IdentDistrib (g d ∘ Z) (base (n d)) P P) :
    IndepFun (fun ω => f (X ω) (Z ω)) (fun ω => g (X ω) (Z ω)) P := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
  intro S T hs ht
  let a (j : ℕ) := P (base j ⁻¹' S)
  let b (j : ℕ) := P (base j ⁻¹' T)
  have ma : Measurable a := measurable_of_countable _
  have mb : Measurable b := measurable_of_countable _
  have mm : Measurable m := measurable_of_countable _
  have mn : Measurable n := measurable_of_countable _
  have h₁ : P ((fun ω => f (X ω) (Z ω)) ⁻¹' S) = ∫⁻ ω, a (m (X ω)) ∂P :=
    (word_average mx mz hi f mf hs).trans (lintegral_congr fun ω =>
      (lf (X ω)).measure_mem_eq hs)
  have h₂ : P ((fun ω => g (X ω) (Z ω)) ⁻¹' T) = ∫⁻ ω, b (n (X ω)) ∂P :=
    (word_average mx mz hi g mg ht).trans (lintegral_congr fun ω =>
      (lg (X ω)).measure_mem_eq ht)
  rw [h₁,h₂]
  let pair (d : D) (z : E) := (f d z,g d z)
  have mp (d : D) : Measurable (pair d) := (mf d).prodMk (mg d)
  refine (word_average mx mz hi pair mp (hs.prod ht)).trans ?_
  have eq := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (ma.comp (mm.comp mx)) (mb.comp (mn.comp mx)) (hind.comp ma mb)
  refine Eq.trans (lintegral_congr ?_) eq
  intro ω
  exact ((ind (X ω)).measure_inter_preimage_eq_mul S T hs ht).trans
    (congrArg₂ (· * ·) ((lf (X ω)).measure_mem_eq hs) ((lg (X ω)).measure_mem_eq ht))

end TetrominoDeposition.Ring.Passages
