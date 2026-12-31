/- Le Chen. V.2. One event for both extremes and every open interval. Adapt
Shells.Selected.Cluster.union, retaining outer probabilities until the final measurable hull. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Assembly.Miss
public import TetrominoDeposition.Sh.CutMass.Meetings.Assembly.Inside
public import TetrominoDeposition.Shells.Selected.ClusterScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Assembly

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

universe u

open Selected.Cluster

variable {S : Scales} {g : ℝ → ℝ} {T : Time} {A : Sources} {M m : ℕ}
  {θ κ δ c d r r₀ : ℝ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Counts}

lemma collect (hs : S.Physical g) (hT : 1 ≤ (T:ℝ)) (hθ : 0 < θ) (hc : 0 < c)
    (hm : MissBound.{u} S (g 0) c d r₀)
    (h : Scheme T θ κ δ c d M m r) (hr : r₀ ≤ r) (ht : S.t₀ ≤ r)
    (hn : Clocks P N) {E F : Set Ω}
    (hwide : ∀ ω ∈ E, ∀ p q,
      Near T A (S.B ((T:ℝ)^(1-κ))) (N ω) p → Near T A (S.B ((T:ℝ)^(1-κ))) (N ω) q →
        ∀ b, p.On none b → |(p.site b : ℝ) - q.site b| ≤ (T:ℝ)^(-δ)*S.W T)
    (hcost : ∀ ω ∈ F, ∀ p, Near T A (S.B ((T:ℝ)^(1-κ))) (N ω) p →
      ∀ a b, p.On none a → p.On none b → (T:ℝ)^(1-κ) ≤ time b - time a →
        cost (g 0) (p.restrict a b) ≤ (T:ℝ)^(θ/4) * S.B (time b - time a)) :
    ∃ G : Set Ω, MeasurableSet G ∧
      P.real Gᶜ ≤ P.real Eᶜ + P.real Fᶜ + 2*M*Real.exp (-c*m) ∧
      ∀ ω ∈ G, MeetsOften T A ((T:ℝ)^(1-θ)) (S.B ((T:ℝ)^(1-κ))) (N ω) := by
  let X := fun (j : ℕ) (right : Bool) =>
    {ω | Avoid (g 0) (j*(m*r)-T) r (d*S.W r) (c*m*S.B r) m T A right (N ω)}
  let U := fun j => X j true ∪ X j false
  let bad := (Eᶜ ∪ Fᶜ) ∪ ⋃ j ∈ Finset.range M, U j
  have hT₀ := zero_lt_one.trans_le hT
  have hT' : 0 < T := hT₀
  have hL := mul_pos (Nat.cast_pos.mpr h.panels) h.pos
  have hu (j : ℕ) (hj : j ∈ Finset.range M) : P.real (U j) ≤ 2*Real.exp (-c*m) := by
    have hl : -(T:ℝ) ≤ j*(m*r)-T := by
      linarith only [mul_nonneg (Nat.cast_nonneg j) hL.le]
    have he : (j:ℝ)*(m*r)-T+m*r ≤ 0 := by
      linarith only [piece_end hL h.fill (Finset.mem_range.mp hj)]
    have hx (right : Bool) := hm r hr T hT' A right m h.panels _ hl he Ω P N hn
    rw [two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add (hx true) (hx false))
  have hv : P.real (⋃ j ∈ Finset.range M, U j) ≤ 2*M*Real.exp (-c*m) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hu).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  refine ⟨(toMeasurable P bad)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · rw [compl_compl,Measure.real,measure_toMeasurable]
    exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) hv)
  intro ω hω
  have ha : ω ∉ bad := fun h' => hω (subset_toMeasurable _ _ h')
  have hw : ω ∈ E := Classical.byContradiction fun h' => ha (.inl (.inl h'))
  have hf : ω ∈ F := Classical.byContradiction fun h' => ha (.inl (.inr h'))
  refine meets (hs.pos _ (Real.rpow_pos_of_pos hT₀ _)).le h.panels h.pos h.fill h.fit
    (h.duration.trans h.panel_piece) (h.pay hs hT₀ hc ht) (h.wide hs hT hθ ht)
    (hcost ω hf) (hwide ω hw) ?_
  intro j hj right hbad
  apply ha
  refine .inr (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,?_⟩)
  cases right
  · exact .inr hbad
  · exact .inl hbad

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Assembly
