/-
T:sh-order, unit 7. Measurability of the two price integrals and the density representation.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Bar.PriceIntProofTable

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell

universe u

namespace PriceIntProof

/-- Restrict to the good clocks before extending by zero. This also
handles an empty good set. -/
private lemma guarded {X : Type u} [MeasurableSpace X] {S : Set X} (hS : MeasurableSet S)
    {A : X → Prop} [∀ x, Decidable (A x)] {f : X → ℝ}
    (ha : MeasurableSet {x : S | A x}) (hf : Measurable fun x : S => f x) :
    Measurable (fun x => if x ∈ S ∧ A x then f x else 0) := by
  refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
  · have hm : Measurable (fun x : S => if A x then f x else 0) :=
      Measurable.ite ha hf measurable_const
    convert hm using 1
    funext x
    by_cases h : A x <;> simp [Set.domRestrict, x.property, h]
  · have he : (Sᶜ : Set X).domRestrict (fun x => if x ∈ S ∧ A x then f x else 0) =
        fun _ => (0 : ℝ) := by
      funext x
      exact ite_eq_right fun h => x.2 h.1
    rw [he]
    exact measurable_const

variable {Ω : Type u} [MeasurableSpace Ω] {N : Ω → Counts} {S : Set Ω}

/-- Extension by zero off the price section and off the good clocks. -/
def onPrices (N : Ω → Counts) (S : Set Ω) (H : ℝ) (l : Ordered.Offers)
    (f : Counts → Time → Exchange.Cut → ℝ → ℝ) (q : (Exchange.Cut × Ω) × ℝ) : ℝ :=
  let r := (H - q.1.1.1).toNNReal
  if q.1.2 ∈ S ∧ q.2 ∈ priceSet move (N q.1.2) edgeMarks r H.toNNReal l q.1.1 then
    f (N q.1.2) r q.1.1 q.2
  else 0

lemma joint (fixed : ScoresMeas.{u}) (hN : Measurable N) (hS : MeasurableSet S)
    (hg : ∀ ω ∈ S, good (N ω)) (H : ℝ) (l : Ordered.Offers) :
    Measurable (onPrices N S H l fun n r o => priceInt stay move n edgeMarks r H.toNNReal l o) ∧
    ∀ L, Measurable (onPrices N S H l fun n r o =>
      cappedInt stay move n edgeMarks r H.toNNReal l o L) := by
  let D : Set ((Exchange.Cut × Ω) × ℝ) := {q | q.1.2 ∈ S}
  have hd : MeasurableSet D := hS.preimage measurable_fst.snd
  have hω : Measurable (fun q : D => q.val.1.2) := measurable_subtypeVal.fst.snd
  have ho : Measurable (fun q : D => q.val.1.1) := measurable_subtypeVal.fst.fst
  have hr : Measurable (fun q : D => H - q.val.1.1.1) := measurable_const.sub ho.fst
  have fields := (Table.moving fixed (fun q : D => hg q.val.1.2 q.property)
    (hN.comp hω) hr measurable_subtypeVal.snd H.toNNReal l).integrands ho
  exact ⟨guarded hd fields.1 fields.2.1, fun L => guarded hd fields.1 (fields.2.2 L)⟩

/-- The same integration step works for every cap, even a nonpositive one. -/
lemma integral_meas {H : ℝ} {l : Ordered.Offers} (hg : ∀ ω ∈ S, good (N ω))
    {f : Counts → Time → Exchange.Cut → ℝ → ℝ} (hf : Measurable (onPrices N S H l f)) :
    Measurable (fun x : Exchange.Cut × Ω => if x.2 ∈ S then
      ∫ bp in priceSet move (N x.2) edgeMarks (H - x.1.1).toNNReal H.toNNReal l x.1,
        f (N x.2) (H - x.1.1).toNNReal x.1 bp else 0) := by
  have he : (fun x : Exchange.Cut × Ω => ∫ bp, onPrices N S H l f (x, bp)) =
      (fun x : Exchange.Cut × Ω => if x.2 ∈ S then
        ∫ bp in priceSet move (N x.2) edgeMarks (H - x.1.1).toNNReal H.toNNReal l x.1,
          f (N x.2) (H - x.1.1).toNNReal x.1 bp else 0) := by
    funext x
    by_cases hx : x.2 ∈ S
    · have hs := (priceSection _ (hg x.2 hx) (H - x.1.1).toNNReal H.toNNReal l x.1).1
      rw [ite_eq_left hx, ← integral_indicator hs]
      simp only [onPrices, hx, true_and, indicator_apply]
    · simp [onPrices, hx]
  rw [← he]
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

end PriceIntProof

open PriceIntProof

theorem barDensMeas (fixed : ScoresMeas.{u}) : BarDensMeas.{u} := by
  intro Ω _ N S hN hS hg H l
  have hm := ENNReal.measurable_ofReal.comp (joint fixed hN hS hg H l).1
  unfold barDens
  simpa only [Function.comp_def, onPrices, apply_ite ENNReal.ofReal,
    ENNReal.ofReal_zero] using hm

theorem priceIsDens : PriceIsDens.{u} := by
  intro Ω _ P _ N W ζ g S _ hG n l o ω
  by_cases hω : ω ∈ S
  · let H := (n : ℝ) ^ (1 + ζ)
    obtain ⟨hs, -, hp, hi⟩ := priceSection _ (hG.2.2.1 ω hω)
      (H - o.1).toNNReal H.toNNReal l o
    have he := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hp)
    rw [← lintegral_indicator hs] at he
    simpa only [barFamily, hω, ite_true, barDens, true_and, indicator_apply, H] using he
  · simp [barFamily, barDens, hω]

namespace PriceIntProof

section Bounds

variable {n : Counts} {r hor : Time} {l : Ordered.Offers} {o : Exchange.Cut}
  {b L : ℝ}

/-- Clipping both terms preserves nonnegativity. -/
private lemma clipped_nonneg (hL : 0 < L) :
    0 ≤ cappedInt stay move n edgeMarks r hor l o L b := by
  unfold cappedInt
  split_ifs
  · exact add_nonneg (le_min hL.le (le_max_right _ _)) (le_min hL.le (le_max_right _ _))
  · exact le_rfl

/-- Raising the two comparison totals and then clipping the gains can
only reduce the sum. -/
private lemma clipped_le :
    cappedInt stay move n edgeMarks r hor l o L b ≤ priceInt stay move n edgeMarks r hor l o b := by
  unfold cappedInt
  split_ifs
  · exact add_le_add
      ((min_le_right _ _).trans (max_le_max (sub_le_sub_left (le_max_left _ _) _) le_rfl))
      ((min_le_right _ _).trans (max_le_max (sub_le_sub_left (le_max_left _ _) _) le_rfl))
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

/-- Two gains at most L, over an interval of length 2L. -/
private lemma clipped_integral (hL : 0 < L) (A : Set ℝ) :
    (∫ b in A, cappedInt stay move n edgeMarks r hor l o L b) ≤ 4 * L ^ 2 := by
  let d := deltaVal n edgeMarks hor l
  let I := Icc (d - L) (d + L)
  have hi : Integrable (I.indicator fun _ : ℝ => 2 * L) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have hn (b : ℝ) : 0 ≤ I.indicator (fun _ => 2 * L) b :=
    indicator_nonneg (fun _ _ => by positivity) _
  have hb (b : ℝ) : cappedInt stay move n edgeMarks r hor l o L b ≤
      I.indicator (fun _ => 2 * L) b := by
    unfold cappedInt
    split_ifs with h
    · have hmem : b ∈ I := by
        change |b - d| ≤ L at h
        rw [abs_le] at h
        exact ⟨by linarith, by linarith⟩
      rw [indicator_of_mem hmem, two_mul]
      exact add_le_add (min_le_left _ _) (min_le_left _ _)
    · exact hn b
  refine (integral_mono_of_nonneg (.of_forall fun _ => clipped_nonneg hL)
    hi.integrableOn (.of_forall hb)).trans ?_
  refine (setIntegral_le_integral hi (.of_forall hn)).trans_eq ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  ring

end Bounds

end PriceIntProof

theorem familyPrice (fixed : ScoresMeas.{u}) : FamilyPrice.{u} := by
  intro Ω _ P _ N W ζ g S hN hG n l
  let H := (n : ℝ) ^ (1 + ζ)
  have hg := hG.2.2.1
  have h := joint fixed hN.1 hG.1 hg H l
  refine ⟨integral_meas hg h.1, fun L => integral_meas hg (h.2 L), ?_, ?_⟩
  · intro o ω
    simp only [barFamily]
    split_ifs with hw
    · exact integral_nonneg (priceSection _ (hg ω hw) _ _ l o).2.2.1
    · exact le_rfl
  · intro L hL o ω
    simp only [barFamily]
    split_ifs with hw
    · exact ⟨integral_nonneg fun _ => clipped_nonneg hL,
        integral_mono_of_nonneg (.of_forall fun _ => clipped_nonneg hL)
          (priceSection _ (hg ω hw) _ _ l o).2.2.2 (.of_forall fun _ => clipped_le),
        clipped_integral hL _⟩
    · exact ⟨le_rfl, le_rfl, by positivity⟩

end TetrominoDeposition.Bar
