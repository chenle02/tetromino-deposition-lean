/-
Le Chen. Second step of clause (a): the gain rate (E:power-gain-rate). The generator of the
mean score at the origin has two launch terms: an S launch adds 1, an E launch adds max(1,
β(0), -β(-1)) in physical bonds β. By translation E max(1, β(0), -β(-1)) ≥ E|β(0)|/2, so
E|w_r(0)| ≤ 2d·rate − 2·drift, where rate is the right derivative of the mean score in sticky
time. (M2).
-/
module

public import TetrominoDeposition.Speed.GradientSubadd
public import TetrominoDeposition.Cell.GeneratorClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed

open Graphical Cell Ages

universe v

/-- The readout at the origin. -/
lemma read_origin : LocalRead {0} (fun h : Profile ℝ => h 0) where
  nonempty := Finset.singleton_nonempty 0
  measurable := measurable_pi_apply 0
  agrees := fun _ _ h => h (by simp)
  mono := fun _ _ h => h 0
  add_const := fun _ _ => rfl

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The mean physical score at the origin at sticky time r (no drift removed). -/
def meanAt (u r : ℝ) : ℝ :=
  readMean X.law X.N X.B (u / X.d) (fun h : Profile ℝ => h 0) (r / X.α)

/-- The generator at physical time t'. -/
def genAt (u t' : ℝ) : ℝ :=
  localGenerator X.α (u / X.d) {0}
    (fun G => readMean X.law X.N X.B (u / X.d) G t') (fun h : Profile ℝ => h 0)

/-- The right derivative of `meanAt` in sticky time. -/
def rateAt (u r : ℝ) : ℝ := genAt X u (r / X.α) / X.α

lemma intensity_true : (intensity X.α true : ℝ) = X.α := rfl

lemma intensity_false : (intensity X.α false : ℝ) = 1 - X.α := by
  have h : fraction X.α ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    exact X.α.property.2
  unfold intensity
  simp only [Bool.false_eq_true, if_false]
  rw [NNReal.coe_sub h, NNReal.coe_one]
  rfl

lemma meanAt_continuousOn (u : ℝ) : ContinuousOn (meanAt X u) (Ici 0) := by
  have hG := scoreGenerator.{v} X.α X.pos Ω X.law X.N X.B X.clocks (u / X.d) {0} _ read_origin
  have hc : ContinuousOn (readMean X.law X.N X.B (u / X.d) (fun h : Profile ℝ => h 0))
      (Ici 0) := hG.1.1
  exact hc.comp (continuousOn_id.div_const _)
    (fun r (hr : 0 ≤ r) => div_nonneg hr X.pos.le)

lemma meanAt_deriv (u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (meanAt X u) (rateAt X u r) (Ici r) r := by
  have hG := scoreGenerator.{v} X.α X.pos Ω X.law X.N X.B X.clocks (u / X.d) {0} _ read_origin
  have h1 : HasDerivWithinAt (readMean X.law X.N X.B (u / X.d) (fun h : Profile ℝ => h 0))
      (genAt X u (r / X.α)) (Ici (r / X.α)) (r / X.α) :=
    (hG.1.2 (r / X.α) (div_nonneg hr X.pos.le)).2
  have h2 : HasDerivWithinAt (fun x : ℝ => x / X.α) (1 / X.α) (Ici r) r :=
    ((hasDerivAt_id' r).div_const _).hasDerivWithinAt
  have h3 := h1.comp r h2 (fun x (hx : r ≤ x) => div_le_div_of_nonneg_right hx X.pos.le)
  unfold rateAt
  rw [show genAt X u (r / X.α) / X.α = genAt X u (r / X.α) * (1 / X.α) by ring]
  exact h3

/-- The S launch adds one. -/
lemma launch_false (u t' : ℝ) (ht : 0 ≤ t') :
    readMean X.law X.N X.B (u / X.d) ((fun h : Profile ℝ => h 0) ∘ siteLaunch (u / X.d) (0, false)) t' -
      readMean X.law X.N X.B (u / X.d) (fun h : Profile ℝ => h 0) t' = 1 := by
  have hG := scoreGenerator.{v} X.α X.pos Ω X.law X.N X.B X.clocks (u / X.d) {0} _ read_origin
  have hi : Integrable (fun ω => scoreProfile X.N X.B (u / X.d) t' ω 0) X.law :=
    (hG.1.2 t' ht).1
  have e : ((fun h : Profile ℝ => h 0) ∘ siteLaunch (u / X.d) (0, false)) =
      fun h => h 0 + 1 := by
    funext h
    simp [siteLaunch]
  unfold readMean
  rw [e, integral_add hi (integrable_const 1)]
  simp

/-- The generator as the two launch terms. -/
lemma genAt_eq (u t' : ℝ) (ht : 0 ≤ t') :
    genAt X u t' = X.α * (readMean X.law X.N X.B (u / X.d)
        ((fun h : Profile ℝ => h 0) ∘ siteLaunch (u / X.d) (0, true)) t' -
      readMean X.law X.N X.B (u / X.d) (fun h : Profile ℝ => h 0) t') + (1 - X.α) := by
  unfold genAt localGenerator
  rw [Finset.sum_product, Finset.sum_singleton, Fintype.sum_bool, launch_false X u t' ht,
    intensity_true, intensity_false, mul_one]

/-- The generator is bounded on t' ≥ 0. -/
lemma genAt_bounds (u t' : ℝ) (ht : 0 ≤ t') :
    0 ≤ genAt X u t' ∧ genAt X u t' ≤ 2 * (1 + 2 * (bondCost X.α + |u / X.d|)) := by
  have hG := scoreGenerator.{v} X.α X.pos Ω X.law X.N X.B X.clocks (u / X.d) {0} _ read_origin
  have hb (e : Bool) := hG.2.2 (0, e) t' ht
  have hi (e : Bool) : 0 ≤ (intensity X.α e : ℝ) ∧ (intensity X.α e : ℝ) ≤ 1 := by
    cases e
    · rw [intensity_false]; exact ⟨sub_nonneg.mpr X.α.property.2, by linarith [X.α.property.1]⟩
    · rw [intensity_true]; exact ⟨X.α.property.1, X.α.property.2⟩
  unfold genAt localGenerator
  rw [Finset.sum_product, Finset.sum_singleton, Fintype.sum_bool]
  obtain ⟨b1, b1'⟩ := hb true
  obtain ⟨b0, b0'⟩ := hb false
  obtain ⟨i1, i1'⟩ := hi true
  obtain ⟨i0, i0'⟩ := hi false
  set C := 1 + 2 * (bondCost X.α + |u / X.d|)
  refine ⟨add_nonneg (mul_nonneg i1 b1) (mul_nonneg i0 b0), ?_⟩
  have k1 := mul_le_mul i1' b1' b1 zero_le_one
  have k0 := mul_le_mul i0' b0' b0 zero_le_one
  linarith

lemma rateAt_bounds (u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ rateAt X u r ∧ rateAt X u r ≤ 2 * (1 + 2 * (bondCost X.α + |u / X.d|)) / X.α := by
  obtain ⟨h0, h1⟩ := genAt_bounds X u (r / X.α) (div_nonneg hr X.pos.le)
  exact ⟨div_nonneg h0 X.pos.le, div_le_div_of_nonneg_right h1 X.pos.le⟩

lemma slab_zero_eq (r : ℝ) : X.slab 0 r = initialWindow (X.physical r) := by
  apply Subtype.ext
  simp [Diagram.slab, moveWindow, initialWindow, physical_zero]

/-- The gradient at age r in terms of the physical score profile at time r/α. -/
lemma gradient_profile (u r : ℝ) (y : ℤ) (ω : Ω) :
    X.gradient 0 r u y ω = X.d * (scoreProfile X.N X.B (u / X.d) (r / X.α) ω (y+1) -
      scoreProfile X.N X.B (u / X.d) (r / X.α) ω y + u / X.d) := by
  unfold Diagram.gradient bond scoreProfile scoreFromZero
  rw [slab_zero_eq]
  rfl

lemma profile_integrable (u t' : ℝ) (y : ℤ) :
    Integrable (fun ω => scoreProfile X.N X.B (u / X.d) t' ω y) X.law :=
  lineScore_integrable X y _ _

/-- The pointwise E-launch bound: half the two one-sided bond parts. -/
lemma launch_pointwise (a b c : ℝ) :
    (max (b - a) 0 + max (c - a) 0) / 2 ≤ max (a + 1) (max b c) - a := by
  have hb : b ≤ max (a + 1) (max b c) := le_max_of_le_right (le_max_left _ _)
  have hc : c ≤ max (a + 1) (max b c) := le_max_of_le_right (le_max_right _ _)
  have ha : a + 1 ≤ max (a + 1) (max b c) := le_max_left _ _
  have k1 : max (b - a) 0 ≤ max (a + 1) (max b c) - a := max_le (by linarith) (by linarith)
  have k2 : max (c - a) 0 ≤ max (a + 1) (max b c) - a := max_le (by linarith) (by linarith)
  linarith

lemma abs_eq_parts (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]

/-- The gain rate: the mean absolute gradient is at most 2d·rate − 2·drift. -/
theorem gradient_abs_le (u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ ω, |X.gradient 0 r u 0 ω| ∂X.law ≤ 2 * X.d * rateAt X u r - 2 * X.drift := by
  have hd0 : 0 < X.d := Real.sqrt_pos.2 X.pos
  have ht : 0 ≤ r / X.α := div_nonneg hr X.pos.le
  set t' := r / X.α with ht'
  set v := u / X.d
  set S := fun ω => scoreProfile X.N X.B v t' ω
  have p0 := profile_integrable X u t' 0
  have p1 := profile_integrable X u t' 1
  have pm := profile_integrable X u t' (-1)
  -- the bonds at 0 and -1
  set β0 := fun ω => S ω 1 - S ω 0 + v
  set β1 := fun ω => S ω 0 - S ω (-1) + v
  have iβ0 : Integrable β0 X.law := (p1.sub p0).add (integrable_const v)
  have iβ1 : Integrable β1 X.law := (p0.sub pm).add (integrable_const v)
  -- translation: the bond at -1 has the law of the bond at 0
  have htr : ∫ ω, max (-β1 ω) 0 ∂X.law = ∫ ω, max (-β0 ω) 0 ∂X.law := by
    have hL := (scoreLaws.{v}.2.2 (cellLaw X.α) Ω X.law X.N (marks ∘ X.B)
      (cell_inputs X.clocks)).1 (-1)
    have hΦ : Measurable (fun T : ScoreField =>
        max (-bond T (initialWindow t'.toNNReal) v 0) 0) :=
      ((bond_meas _ _ 0).neg).max measurable_const
    have hI := (hL.comp hΦ).integral_eq
    have e1 : (fun ω => max (-β1 ω) 0) = (fun T : ScoreField =>
        max (-bond T (initialWindow t'.toNNReal) v 0) 0) ∘
        (fun ω => shift (-1) (scores (X.N ω) ((marks ∘ X.B) ω))) := by
      funext ω
      simp [β1, S, scoreProfile, scoreFromZero, bond, shift, scores]
    have e2 : (fun ω => max (-β0 ω) 0) = (fun T : ScoreField =>
        max (-bond T (initialWindow t'.toNNReal) v 0) 0) ∘
        (fun ω => scores (X.N ω) ((marks ∘ X.B) ω)) := by
      funext ω
      simp [β0, S, scoreProfile, scoreFromZero, bond, scores]
    rw [e1, e2]
    exact hI
  -- the E-launch term
  set G := fun ω => max (S ω 0 + 1) (max (S ω 1 + v) (S ω (-1) - v))
  have iG : Integrable G X.law :=
    ((p0.add (integrable_const 1)).sup ((p1.add (integrable_const v)).sup
      (pm.sub (integrable_const v))))
  have hgen := genAt_eq X u t' ht
  have hlaunch : readMean X.law X.N X.B v ((fun h : Profile ℝ => h 0) ∘ siteLaunch v (0, true)) t' -
      readMean X.law X.N X.B v (fun h : Profile ℝ => h 0) t' = ∫ ω, (G ω - S ω 0) ∂X.law := by
    unfold readMean
    rw [integral_sub iG p0]
    congr 1
  -- the bound on the mean absolute bond
  have q0 : Integrable (fun ω => max (β0 ω) 0) X.law := iβ0.pos_part
  have q0' : Integrable (fun ω => max (-β0 ω) 0) X.law := iβ0.neg.pos_part
  have q1' : Integrable (fun ω => max (-β1 ω) 0) X.law := iβ1.neg.pos_part
  have qG : Integrable (fun ω => 2 * (G ω - S ω 0)) X.law := (iG.sub p0).const_mul 2
  have hβ : ∫ ω, |β0 ω| ∂X.law ≤ 2 * ∫ ω, (G ω - S ω 0) ∂X.law := by
    have e1 : ∫ ω, |β0 ω| ∂X.law = ∫ ω, max (β0 ω) 0 ∂X.law + ∫ ω, max (-β1 ω) 0 ∂X.law := by
      rw [htr, ← integral_add q0 q0']
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => abs_eq_parts _)
    rw [e1, ← integral_add q0 q1', ← integral_const_mul]
    refine integral_mono (q0.add q1') qG fun ω => ?_
    have := launch_pointwise (S ω 0) (S ω 1 + v) (S ω (-1) - v)
    simp only [β0, β1, G]
    have e2 : S ω 1 + v - S ω 0 = S ω 1 - S ω 0 + v := by ring
    have e3 : S ω (-1) - v - S ω 0 = -(S ω 0 - S ω (-1) + v) := by ring
    rw [e2, e3] at this
    linarith
  -- assemble
  have hgrad : ∫ ω, |X.gradient 0 r u 0 ω| ∂X.law = X.d * ∫ ω, |β0 ω| ∂X.law := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    show |X.gradient 0 r u 0 ω| = X.d * |β0 ω|
    rw [gradient_profile, abs_mul, abs_of_pos hd0]
    simp only [β0, S, v, zero_add, ht']
  have hrate : rateAt X u r = (∫ ω, (G ω - S ω 0) ∂X.law) + (1 - X.α) / X.α := by
    unfold rateAt
    have hα : (X.α : ℝ) ≠ 0 := X.pos.ne'
    rw [← ht', hgen, hlaunch]
    field_simp
  rw [hgrad, hrate]
  unfold Diagram.drift
  have := mul_le_mul_of_nonneg_left hβ hd0.le
  nlinarith

end TetrominoDeposition.Speed
