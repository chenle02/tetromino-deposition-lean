/-
Le Chen. P:sh-chord A4a. Moments of the chosen ramp and its changes. Use the same cut level on
each copy and the product comparison space. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Median.Selection

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.Median

open Graphical Cell Cell.Chord

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {b : Bool} {B : ℝ → ℝ} {F G U : Ω → ℝ}
  {D q r m z Z A C R S W Y : ℝ}

/-- Properties of the selected tail needed by all the comparisons. -/
structure Chosen (P : Measure Ω) (F : Ω → ℝ) (b : Bool)
    (m z q r S : ℝ) : Prop where
  source : Source P F m q r S
  order : 100 ≤ q
  pos : 0 < z
  large : 1 ≤ r
  scale : 0 < S
  band : sideMass P F b m ((1-1/q)*z) ≤ Real.exp 8*r^(-q)

variable {F' : Ω' → ℝ}

omit [IsProbabilityMeasure P] in
lemma Chosen.price (hs : Chosen P F b m z q r S) : 0 < r^(-q) :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le hs.large) _

omit [IsProbabilityMeasure P] in
lemma Chosen.rare (hs : Chosen P F b m z q r S) (he : IdentDistrib F' F Q P) :
    RareRamp Q (rampTail b m z q ∘ F') (r^(-q)) q S :=
  copyRamp hs.source he hs.pos (by linarith [hs.order]) hs.band

lemma Chosen.own (hs : Chosen P F b m z q r S) :
    RareRamp P (rampTail b m z q ∘ F) (r^(-q)) q S :=
  hs.rare (IdentDistrib.refl hs.source.meas)

lemma Chosen.escaped (hs : Chosen P F b m z q r S)
    (he : IdentDistrib U F P P) (hR : 1 ≤ R)
    (hu : P.real {ω | Z < |F ω-U ω|} ≤ R^(-(10000:ℝ))*r^(-q)) :
    excessMoments P ((rampTail b m z q ∘ F)-(rampTail b m z q ∘ U))
      Z R (r^(-q)) 48 S := by
  refine difference_excess hs.own.thin (hs.rare he).thin hR hs.price hs.order
    hs.scale le_rfl (le_trans (measureReal_mono ?_) hu)
  intro ω hω
  exact lt_of_lt_of_le hω (ramp_short b m z q (F ω) (U ω))

lemma rampBounds (hs : Source P F m q r S)
    (hl : rampLevel P F B b m z q r A (Real.exp 8) S)
    (hr : 1 ≤ r) (hq : 8 ≤ q) (hC : 12*Real.exp 8 ≤ C) :
    rampMoment P (rampTail b m z q ∘ F) z q (r^(-q)) C S := by
  have hu := hl.2.2.2.2.2 1 (by constructor <;> norm_num)
  simp only [Nat.cast_one] at hu
  have hh := ramp_half hs.median b hl.1 hq
  have hg : RareRamp P (rampTail b m z q ∘ F) (r^(-q)) q S :=
    ⟨hs.ramp b hl.1 hq,(active_bound P F b m z q).trans hu⟩
  have hp := zero_lt_one.trans_le hr
  exact ⟨hg.thin.square,hh,ramp_floor hs.meas hl.1 hq hg.thin.square hh hl.2.1,
    hg.square (by positivity) hq hC⟩

lemma chosenFacts (hs : Source P F m q r S)
    (hl : rampLevel P F B b m z q r A (Real.exp 8) S)
    (hq : 100 ≤ q) (hr : 1 ≤ r) (hS : 0 < S) (hD : 1 ≤ D) :
    Chosen P F b m z q r S ∧ rampLevel P F B b m z q r A (rampCost D) S ∧
    rampMoment P (rampTail b m z q ∘ F) z q (r^(-q)) (rampCost D) S := by
  have hu := hl.2.2.2.2.2 1 (by constructor <;> norm_num)
  simp only [Nat.cast_one] at hu
  have hc := (ramp_cost hD).2.2.1
  have he : Real.exp 8 ≤ rampCost D := by linarith [ramp_exp]
  have hr' := zero_lt_one.trans_le hr
  refine ⟨⟨hs,hq,hl.1,hr,hS,hu⟩,?_,rampBounds hs hl hr (by linarith) hc⟩
  exact ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.1,hl.2.2.2.2.1,fun i hi =>
    (hl.2.2.2.2.2 i hi).trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

lemma Chosen.change (hs : Chosen P F b m z q r S)
    (he : IdentDistrib U F P P) (hR : 1 ≤ R)
    (hZ : S ≤ R*Z) (hD : 1 ≤ D)
    (hu : P.real {ω | Z < |F ω-U ω|} ≤ R^(-(10000:ℝ))*r^(-q)) :
    changeRamp P F (rampTail b m z q ∘ F) U (rampTail b m z q ∘ U)
      Z R (r^(-q)) (rampCost D) S := by
  have hh := hs.escaped he hR hu
  obtain ⟨hc,hc',_⟩ := ramp_cost hD
  refine ⟨?_,excess_more hh hc hR hs.price hs.scale,
    full_difference hs.own (hs.rare he) hR hs.price hs.scale hZ hh hc'⟩
  have h₁ : F-U = (fun ω => F ω-m)-(fun ω => U ω-m) := by
    ext ω
    simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
  rw [h₁]
  apply difference_excess hs.source.thin (hs.source.copy he).thin
    hR hs.price hs.order hs.scale hc
  rw [← h₁]
  exact hu

variable {J : Ω' → Ω}

omit [IsProbabilityMeasure P] in
lemma liftedGain (hs : Chosen P F b m z q r S) (hg : IdentDistrib G F P P)
    (hj : MeasurePreserving J Q P) (hu : IdentDistrib F' F Q P)
    (hR : 1 ≤ R) (hZ : 0 ≤ Z)
    (he : Q.real {ω | F' ω+Z < max (F (J ω)) (G (J ω))} ≤ R^(-(10500:ℝ))*r^(-q)) :
    let Φ := rampTail b m z q
    (∫ ω, max (Φ (F ω)) (Φ (G ω)) ∂P)-(∫ ω, Φ (F ω) ∂P) ≤
      3*Real.exp 8*r^(-q)*Z + 75*R^(-(8000:ℝ))*S*r^(-q) := by
  intro Φ
  have hf := ramp_pull hj hs.source.meas
  have hg' := ramp_pull hj hg.aemeasurable_fst
  have hm := hf.aemeasurable_fst.max hg'.aemeasurable_fst
  have hn : NullMeasurableSet {ω | F' ω+Z < max (F (J ω)) (G (J ω))} Q :=
    nullMeasurableSet_lt (hu.aemeasurable_fst.add aemeasurable_const) hm
  have h₁ := he.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
    hR (by norm_num : -(10500:ℝ) ≤ -10000)) hs.price.le)
  have hc := triple_gain (hs.rare hf) (hs.rare (hg'.trans hg)) (hs.rare hu) hR
    hs.price hs.order hs.scale hZ hn h₁
    (fun ω h => ramp_compare b m z q hZ (le_of_not_gt h))
  have hΦ := ramp_meas b m z q
  have h₂ := ramp_pull hj ((hΦ.comp_aemeasurable hs.source.meas).max
    (hΦ.comp_aemeasurable hg.aemeasurable_fst))
  exact (congrArg₂ (· - ·) h₂.integral_eq.symm (hu.comp hΦ).integral_eq.symm).trans_le hc

lemma firstChange (hs : Chosen P F b m z q r S) (hg : IdentDistrib G F P P)
    (hR : 1 ≤ R) (hD : 1 ≤ D) (hA : 1 ≤ A) (hY : 0 < Y) (hS : S ≤ R*Y)
    (hu : ∃ F' : Ω × Ω × Ω → ℝ, IdentDistrib F' F (P.prod (P.prod P)) P ∧
      (P.prod (P.prod P)).real {ω | F' ω+D*A*Y < max (F ω.1) (G ω.1)} ≤ R^(-(10500:ℝ))*r^(-q)) :
    let Φ := rampTail b m z q
    let f := Φ ∘ F
    let g := Φ ∘ G
    (∫ ω, |f ω-g ω| ∂P) = 2*((∫ ω, max (f ω) (g ω) ∂P)-(∫ ω, f ω ∂P)) ∧
    (∫ ω, |f ω-g ω| ∂P) ≤ firstCost D*A*Y*r^(-q) := by
  intro Φ f g
  obtain ⟨F',ht,he⟩ := hu
  have hj : MeasurePreserving Prod.fst (P.prod (P.prod P)) P := measurePreserving_fst
  have hd := zero_lt_one.trans_le hD
  have ha := zero_lt_one.trans_le hA
  have h₁ := ramp_pair_identity (hs.own.thin.square.integrable one_le_two)
    (hg.comp (ramp_meas b m z q))
  refine ⟨h₁,h₁.trans_le ?_⟩
  have h₂ := liftedGain hs hg hj ht hR (by positivity) he
  have h₃ := ((tiny_damp hR hs.scale hS).1).trans (le_mul_of_one_le_left hY.le hA)
  dsimp only [comp_apply] at h₂ ⊢
  unfold firstCost
  linarith only [h₂,mul_le_mul_of_nonneg_right h₃ hs.price.le]

lemma secondChange (hs : Chosen P F b m z q r S) (hg : IdentDistrib G F P P)
    (hR : 1 ≤ R) (hA : 1 ≤ A) (hd : D ≤ A) (hY : 0 < Y)
    (he : P.real {ω | D*A*Y < |F ω-G ω|} ≤ R^(-(11000:ℝ))*r^(-q))
    (hu : let Φ := rampTail b m z q
          (∫ ω, |Φ (F ω)-Φ (G ω)| ∂P) ≤ firstCost D*A*W*r^(-q)) :
    let Φ := rampTail b m z q
    (∫ ω, (Φ (F ω)-Φ (G ω))^2 ∂P) ≤ secondCost D R A Y W S (r^(-q)) := by
  have hh := hs.escaped hg hR (raised_cap hR hs.price hA hd hY he)
  have hp : 0 ≤ A^2*Y := by positivity
  exact (cap_first (hs.own.thin.square.sub (hs.rare hg).thin.square) hp).trans
    (add_le_add (mul_le_mul_of_nonneg_left hu hp) hh.2.1)

end TetrominoDeposition.Sh.Link.Median
