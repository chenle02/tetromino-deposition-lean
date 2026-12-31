/-
Le Chen. P:sh-chord, U1: the generating function of the reach is multiplicative in the age.
Book, Chapter 20 ("refreshing the clocks after each change").
-/
module

public import TetrominoDeposition.Sh.ReachRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Reach

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} {e : Bool} {s t : Time} {y : ℤ} {ζ : ℂ}

/-- E ζ^R for the outward reach R of age t. -/
def gen (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (e : Bool) (ζ : ℂ) (t : Time) (y : ℤ) :
    ℂ := ∫ ω, ζ ^ out e (N ω) (B ω) 0 t y ∂P

lemma good_ae (h : Inputs μ P N B) : ∀ᵐ ω ∂P, good (N ω) :=
  (search_event h.1).mono fun _ hw => hw.1

lemma power_meas (ζ : ℂ) (e : Bool) (t : Time) (y : ℤ) :
    Measurable fun r : Catalogue => ζ ^ reading e t y r :=
  (Measurable.of_discrete (f := fun k : ℕ => ζ ^ k)).comp (reading_meas e t y)

lemma gen_read (h : Inputs μ P N B) (e : Bool) (ζ : ℂ) (t : Time) (y : ℤ) :
    gen P N B e ζ t y = ∫ ω, ζ ^ reading e t y (recordOf N B ω) ∂P := by
  refine integral_congr_ae ?_
  filter_upwards [good_ae h] with ω hw
  rw [recordOf,reading_eq hw]

lemma gen_shift (h : Inputs μ P N B) (e : Bool) (ζ : ℂ) (t : Time) (y : ℤ) :
    gen P N B e ζ t y = gen P N B e ζ t 0 := by
  have k := ((catalogue_input_shift h y).comp (power_meas ζ e t 0)).integral_eq
  rw [gen_read h e ζ t 0]
  refine Eq.trans ?_ k
  refine integral_congr_ae ?_
  filter_upwards [good_ae h] with ω hw
  simp only [comp_apply]
  rw [reading_eq (TwoProfiles.good_shift hw y),out_move,zero_add]

/-- Integrate a function of two independent readings, first over the earlier one. -/
lemma split_integral {F : Catalogue × Catalogue → ℂ} (hF : Measurable F) (hb : ∀ z, ‖F z‖ ≤ 1)
    {X Y : Ω → Catalogue} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hi : IndepFun X Y P) :
    ∫ ω, F (X ω,Y ω) ∂P = ∫ ω, ∫ v, F (X v,Y ω) ∂P ∂P := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have e := (indepFun_iff_map_prod_eq_prod_map_map hX hY).1 hi
  rw [← integral_map (f := F) (hX.prodMk hY) hF.aestronglyMeasurable,e,
    integral_prod_symm _ (Integrable.of_bound hF.aestronglyMeasurable 1 (.of_forall hb)),
    integral_map hY ?_]
  · refine integral_congr_ae (.of_forall fun ω => ?_)
    exact integral_map hX (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · exact (hF.stronglyMeasurable.integral_prod_left').aestronglyMeasurable

/-- The later reading, and then the earlier one from the new end. -/
def joined (e : Bool) (ζ : ℂ) (s t : Time) (y : ℤ) (z : Catalogue × Catalogue) : ℂ :=
  ζ ^ reading e t y z.2 * ζ ^ reading e s (y + dir e * reading e t y z.2) z.1

lemma two_readings {X : Type*} [MeasurableSpace X] {p : ℕ → ℂ} {f : X → ℕ} {g : ℕ → X → ℂ}
    (hf : Measurable f) (hg : ∀ j, Measurable (g j)) :
    Measurable fun z : X × X => p (f z.2) * g (f z.2) z.1 := by
  have k : Measurable fun q : X × ℕ => g q.2 q.1 := measurable_from_prod_countable_left hg
  exact ((Measurable.of_discrete (f := p)).comp (hf.comp measurable_snd)).mul
    (k.comp (measurable_fst.prodMk (hf.comp measurable_snd)))

lemma joined_meas (e : Bool) (ζ : ℂ) (s t : Time) (y : ℤ) : Measurable (joined e ζ s t y) :=
  two_readings (p := fun k => ζ ^ k)
    (g := fun j r => ζ ^ reading e s (y + dir e * (j : ℤ)) r)
    (reading_meas e t y) fun _ => power_meas ζ e s _

lemma joined_eq {n : Counts} (hn : good n) (b : Marks) :
    joined e ζ s t y (atCut s (n,b),resumeAt s (n,b)) = ζ ^ out e n b 0 (s+t) y := by
  unfold joined
  dsimp only
  rw [reading_resume hn,reading_cut,reading_eq hn,
    out_cut hn (zero_le : (0:Time) ≤ s) (le_self_add : s ≤ s + t) e,pow_add]

/-- **The semigroup.** -/
lemma gen_add (h : Inputs μ P N B) (hζ : ‖ζ‖ = 1) (e : Bool) (s t : Time) (y : ℤ) :
    gen P N B e ζ (s+t) y = gen P N B e ζ s y * gen P N B e ζ t y := by
  let X := recordOf N B
  let F := joined e ζ s t y
  have hF : Measurable F := joined_meas e ζ s t y
  obtain ⟨hi,hd⟩ := cut_inputs h s
  have mX := (record_meas h)
  have hX := ((atCut_meas s).comp mX).aemeasurable (μ := P)
  have hY := ((resume_meas s).comp mX).aemeasurable (μ := P)
  have e1 : gen P N B e ζ (s+t) y = ∫ ω, F (atCut s (X ω),resumeAt s (X ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [good_ae h] with ω hw
    exact (joined_eq hw (B ω)).symm
  rw [e1]
  refine (split_integral hF (fun z => ?_) hX hY hi).trans ?_
  · simp [F,joined,hζ]
  have inner (z : ℤ) : ∫ v, ζ ^ reading e s z (atCut s (recordOf N B v)) ∂P =
      gen P N B e ζ s y := by
    simp only [reading_cut]
    rw [gen_shift h e ζ s y,← gen_shift h e ζ s z,gen_read h]
  simp only [F,joined,comp_apply,integral_const_mul]
  simp_rw [inner]
  rw [integral_mul_const]
  rw [mul_comm]
  congr 1
  rw [gen_read h e ζ t y]
  exact (hd.comp (power_meas ζ e t y)).integral_eq

end TetrominoDeposition.Sh.Reach
