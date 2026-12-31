/-
Le Chen. An outer bound uniform in the terminal time and site. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalEvent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}

def SafeCost (P : Measure Ω) (D : LocalData Ω) (μ : Gaussian.Law) (A : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
    Sized D A t ∧ ∀ s : Time, s ≤ 2 * (t:Time) → ∀ (y : ℤ) (z : ℝ), 1 ≤ z →
      (P.prod μ).real {w | ¬ Safe D A t s y z w} ≤ C*z^(-M)

lemma safe_cost (hc : MarkedClocks α P D.N D.A) (hA : 1 ≤ A)
    (ht : ∀ᶠ t : ℕ in atTop, Sized D A t) (hp : TerminalPenalty P D)
    (hf : FlatTails P D) (ho : Oscillation μ) : SafeCost P D μ A := by
  intro M hM
  obtain ⟨F,f,hF,hf,hft⟩ := hf
  obtain ⟨J,j,hJ,hj,hjt⟩ := hp
  obtain ⟨G,hG,hg⟩ := profile_tail ho hA hM
  obtain ⟨K,hK,hk⟩ := exp_price hf hM
  obtain ⟨L,hL,hl⟩ := exp_price hj hM
  refine ⟨F*K + J*L + G,by positivity,?_⟩
  filter_upwards [ht,hft,hjt] with t hT hflat hpen
  refine ⟨hT,?_⟩
  intro s hs y z hz
  let U := {ω | z * D.B (2*t) < |height (D.N ω) (D.A ω) s y 0 - (s:ℝ)*D.v|}
  let V := {ω | missed .start y (z * D.width (2*t)) (D.N ω) (D.A ω) s 0}
  let J' := penaltyEvent D s y (D.B (2*t)) z
  let G' := {X | ¬ linearProfile A (D.B t) z y X}
  have cov : (P.prod μ).real {w | ¬ Safe D A t s y z w} ≤
      (P.prod μ).real (((U ∪ V ∪ J') ×ˢ univ) ∪ (univ ×ˢ G')) := by
    apply real_cover
    filter_upwards [good_pair hc μ] with w hw he
    by_contra h
    exact he ⟨hw,Classical.byContradiction fun h' => h (.inr ⟨trivial,h'⟩),
      fun h' => h (.inl ⟨.inr h',trivial⟩),
      le_of_not_gt fun h' => h (.inl ⟨.inl (.inl h'),trivial⟩),
      fun h' => h (.inl ⟨.inl (.inr h'),trivial⟩)⟩
  refine (cov.trans (measureReal_union_le _ _)).trans ?_
  rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,probReal_univ,
    one_mul,mul_one,add_mul,add_mul,mul_assoc F,mul_assoc J]
  exact add_le_add (real_union_two
    ((measureReal_union_le U V).trans ((hflat s hs y z hz).trans
      (mul_le_mul_of_nonneg_left (hk z hz) hF.le)))
    ((hpen s hs y z hz).trans (mul_le_mul_of_nonneg_left (hl z hz) hJ.le)))
    (hg _ _ hT.1 hz _)

end TetrominoDeposition.Endgame
