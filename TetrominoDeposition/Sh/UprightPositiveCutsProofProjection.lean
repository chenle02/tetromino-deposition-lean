/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Project the fixed-ticket IV.3 diameter event from
the two independent clock halves. The outer-measure argument follows UprightRefillProofGiven.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofSlab
public import TetrominoDeposition.Mix.ZeroTails.Box
public import TetrominoDeposition.Shells.LineInput.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales} {g : ℝ → ℝ} {d : Data} {m : Counts} {o : Cut}
  {C c K b ρ ζ ε γ L J : ℝ}

lemma project_ae {E : Set (Ω × Ω)} {R : Ω → Prop}
    (hp : (P.prod P).real Eᶜ ≤ K) (ht : ∀ᵐ x ∂P.prod P, x ∈ E → R x.2) :
    ∃ F : Set Ω, MeasurableSet F ∧ P.real Fᶜ ≤ K ∧ ∀ x ∈ F, R x := by
  let A := {x | ¬ R x}
  refine ⟨(toMeasurable P A)ᶜ,(measurableSet_toMeasurable _ _).compl,?_,
    fun x hx => by by_contra h; exact hx (subset_toMeasurable _ A h)⟩
  have h : (P.prod P) (univ ×ˢ A) ≤ (P.prod P) Eᶜ := by
    apply measure_mono_ae
    filter_upwards [ht] with x he hx
    exact fun hi => hx.2 (he hi)
  rw [Measure.prod_prod,measure_univ,one_mul] at h
  rw [compl_compl,measureReal_def,measure_toMeasurable]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) h).trans hp

lemma projected {H : Time} {A : Ordered.Offers} {B D : ℝ} (hc : Clocks P N)
    (hd : Priced.Uniform.{u} K
      (Priced.Wide (-(H : ℝ)) H B D (.free A.site))) :
    ∃ F : Set Ω, MeasurableSet F ∧ P.real Fᶜ ≤ K ∧ ∀ ω ∈ F, ∀ p q,
      contender (N ω) (pre H) (pre 0) (Free A.site A.offer) B p →
      contender (N ω) (pre H) (pre 0) (Free A.site A.offer) B q →
      ∀ t : Time, t ≤ H → |(p.site (pre t) : ℝ) - q.site (pre t)| ≤ D := by
  let f := Cell.stored N (fun _ => full)
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.ZeroTails.all_sticky hc
  have hf : MeasurePreserving f P (P.map f) := ⟨Cell.stored_meas hm,rfl⟩
  obtain ⟨G,hG,hread,hcost,_⟩ := hd Ω P N hc
  let E := {X | (A.offer,X) ∈ G}
  have hE : MeasurableSet E := hG.preimage (measurable_const.prodMk measurable_id)
  apply project_ae (E := (Prod.map f f ⁻¹' E)ᶜ)
  · rw [compl_compl,measureReal_def,(hf.prod hf).measure_preimage hE.nullMeasurableSet]
    exact hcost A.offer
  · filter_upwards [lineInput.2.2 1 (by norm_num) Ω P N _ hm] with w hw
    intro h p q hp hq t ht
    have hn : ¬ Priced.Wide (-(H : ℝ)) H B D (.free A.site) A.offer
        (Prod.map f f w) := fun h' => h ((hread _ hw.1 hw.2 _).mpr h')
    exact past_close (A := A) (m := N w.2) (U := f w.1) hn hp hq ht

lemma exponent (S : Scales) (hi : Priced.SmallInterval.{u} S) :
    ∃ c : ℝ, 0 < c ∧ FreeDiameter.{u} S c := by
  obtain ⟨c,C,hc,hC,h⟩ := hi 2 1 (1/4) (by norm_num) le_rfl (by constructor <;> norm_num)
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [h] with T ht
  intro a m x hx
  rw [show (3/4:ℝ) = 1 - 1/4 by norm_num]
  exact (ht a m (.free x) hx).2

end TetrominoDeposition.Sh.Upright.Refill.First
