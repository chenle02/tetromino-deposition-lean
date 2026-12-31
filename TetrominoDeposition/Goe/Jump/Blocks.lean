/-
Le Chen. Functionals of the input on separated intervals. A path is cut to an interval [u,v]
and set to zero at u. The cut paths on ordered intervals are independent, so the expectation
of a product of functionals of independent copies and cut paths is the product of the
expectations. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Brownian
public import TetrominoDeposition.Goe.Jump.Couple
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {B : S → ℝ → ℝ}

/-- The path on [u,v], zero at u, and constant outside. -/
def cut (u v : ℝ) (H : ℝ → ℝ) : ℝ → ℝ := fun x => H (max u (min v x)) - H u

lemma cut_on {u v : ℝ} (H : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc u v) : cut u v H x = H x - H u := by
  rw [cut, min_eq_right hx.2, max_eq_right hx.1]

lemma cut_continuous {u v : ℝ} {H : ℝ → ℝ} (hH : Continuous H) : Continuous (cut u v H) := by
  unfold cut
  fun_prop

lemma cut_mem {u v : ℝ} (h : u ≤ v) (x : ℝ) : max u (min v x) ∈ Icc u v :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem cut_independent [IsProbabilityMeasure Q] (hB : TwoSidedMotion Q B) {n : ℕ}
    {u v : Fin n → ℝ} (huv : ∀ i, u i ≤ v i) (ord : ∀ i j, i < j → v i ≤ u j) :
    iIndepFun (fun i σ => cut (u i) (v i) (B σ)) Q := by
  have h := blocks_independent hB (fun i => Icc (u i) (v i)) u (fun i => left_mem_Icc.2 (huv i))
    fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl fun x hx y hy => hx.2.trans ((ord i j h).trans hy.1)
      · exact Or.inr fun x hx y hy => hy.2.trans ((ord j i h).trans hx.1)
  exact h.comp (fun i (g : Icc (u i) (v i) → ℝ) x => g ⟨_, cut_mem (huv i) x⟩) fun i =>
    measurable_pi_iff.2 fun x => measurable_pi_apply _

/-- F reads the input only through its increments on [u,v]. -/
def Local {E : Type*} (u v : ℝ) (F : (ℝ → ℝ → ℝ) × (ℝ → ℝ) → E) : Prop :=
  ∀ k H, Continuous (uncurry k) → Continuous H → F (k, H) = F (k, cut u v H)

/-- **The product formula.** -/
theorem product_integral [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hB : TwoSidedMotion Q B) {T : Type} [MeasurableSpace T] {U : Measure T}
    [IsProbabilityMeasure U] {K : Ω → ℝ → ℝ → ℝ} {n : ℕ} {copy : Fin n → T → ℝ → ℝ → ℝ}
    (cc : ∀ i τ, Continuous (uncurry (copy i τ))) (cK : ∀ ω, Continuous (uncurry (K ω)))
    (law : ∀ i, IdentDistrib (copy i) K U P) (ind : iIndepFun copy U) {u v : Fin n → ℝ}
    (huv : ∀ i, u i ≤ v i) (ord : ∀ i j, i < j → v i ≤ u j)
    {F : Fin n → (ℝ → ℝ → ℝ) × (ℝ → ℝ) → ℂ} (mF : ∀ i, Measurable (F i))
    (lF : ∀ i, Local (u i) (v i) (F i)) :
    ∫ p : T × S, ∏ i, F i (copy i p.1, B p.2) ∂U.prod Q =
      ∏ i, ∫ p : Ω × S, F i (K p.1, B p.2) ∂P.prod Q := by
  have mB : Measurable B := hB.measurable
  have mc (i : Fin n) : Measurable fun σ => cut (u i) (v i) (B σ) :=
    measurable_pi_iff.2 fun x => ((measurable_pi_apply _).comp mB).sub
      ((measurable_pi_apply _).comp mB)
  have i1 := pairs_independent₀ (fun i => (law i).aemeasurable_fst) mc ind
    (cut_independent hB huv ord)
  have i2 := i1.comp F mF
  have m2 (i : Fin n) : AEStronglyMeasurable
      (fun p : T × S => F i (copy i p.1, cut (u i) (v i) (B p.2))) (U.prod Q) := by
    have a := (law i).aemeasurable_fst
    refine ((mF i).comp_aemeasurable (AEMeasurable.prodMk ?_ ?_)).aestronglyMeasurable
    · exact a.comp_fst
    · exact ((mc i).comp measurable_snd).aemeasurable
  have e := i2.integral_fun_prod_eq_prod_integral m2
  simp only [comp_apply] at e
  calc _ = ∫ p : T × S, ∏ i, F i (copy i p.1, cut (u i) (v i) (B p.2)) ∂U.prod Q := by
        refine integral_congr_ae (.of_forall fun p => Finset.prod_congr rfl fun i _ => ?_)
        exact lF i _ _ (cc i p.1) (hB.continuous p.2)
    _ = _ := e.trans (Finset.prod_congr rfl fun i _ => ?_)
  have := transfer_integral (Q := Q) (law i) (F := fun q => F i (q.1, cut (u i) (v i) (B q.2)))
    ((mF i).comp (measurable_fst.prodMk ((mc i).comp measurable_snd)))
  refine this.trans (integral_congr_ae (.of_forall fun p => ?_))
  exact (lF i _ _ (cK p.1) (hB.continuous p.2)).symm

/-! ### Window currents are local -/

lemma current_local {a b y u v : ℝ} (hab : a < b) (hy : y ∈ Icc a b) (hu : u ≤ a) (hv : b ≤ v) :
    Local u v fun q => current q.1 (Icc a b) q.2 y := fun k H hk hH =>
  (current_congr (c := -H u) hab hk hH hy fun x hx => by
    exact (cut_on H ⟨hu.trans hx.1, hx.2.trans hv⟩).trans (sub_eq_add_neg _ _)).symm

lemma increment_local {x y u v : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) :
    Local u v fun q : (ℝ → ℝ → ℝ) × (ℝ → ℝ) => q.2 y - q.2 x := fun k H _ _ => by
  simp only [cut_on H hx, cut_on H hy, sub_sub_sub_cancel_right]

lemma Local.comp₂ {E F G : Type*} {u v : ℝ} {f : (ℝ → ℝ → ℝ) × (ℝ → ℝ) → E}
    {g : (ℝ → ℝ → ℝ) × (ℝ → ℝ) → F} (hf : Local u v f) (hg : Local u v g) (φ : E → F → G) :
    Local u v fun q => φ (f q) (g q) := fun k H hk hH => by
  simp only [hf k H hk hH, hg k H hk hH]

lemma window_measurable (W : Set ℝ) (y : ℝ) :
    Measurable fun q : (ℝ → ℝ → ℝ) × (ℝ → ℝ) => current q.1 W q.2 y :=
  current_measurable measurable_fst measurable_snd W y

lemma value_meas (y : ℝ) : Measurable fun q : (ℝ → ℝ → ℝ) × (ℝ → ℝ) => q.2 y :=
  (measurable_pi_apply y).comp measurable_snd

end TetrominoDeposition.Goe.Jump
