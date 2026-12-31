/- Le Chen. D1, III.2. Book, Chapter 20. Adapted from Sh/UprightTiltedProofFilmMean.lean for
square anchor pay. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Stacking
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.GivenMean
public import TetrominoDeposition.Shells.Costs.FilmMean

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2.Panel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

universe u

open Cell.Chord Shells.Costs Diameter PassageAgreement

/-- A path from zero is one block on the film of the past. -/
lemma stack_block {w : ℝ} {t : Time} {X : Cell.AxisZ} {f : Film}
    (hX : X.2 = Cell.stored frames flags f) {T : ℝ} (hT : T = t) {p : History}
    (hp : FromZero T X p) : Stacked w t 1 f 0 p.displacement (III2.cost w p) := by
  subst hT
  obtain ⟨hp,hs⟩ := hp
  have e : ((1:ℕ):ℝ)*t = t := by simp
  have hL : ∀ s ∈ Ico (0:ℝ) t, ∀ z,
      Launch X (-(t:ℝ)+s) z ↔ Launch (twin f) (-(t:ℝ)+s) z := by
    intro s hs z
    have hn : ¬ 0 < -(t:ℝ)+s := by linarith [hs.2]
    unfold Launch
    rw [ite_eq_right hn,ite_eq_right hn,hX]
    rfl
  obtain ⟨q,hq,a₁,a₂,-,a₃,a₄⟩ := paid_shift _ _ _ _ _ t.2 hL p hp
  refine ⟨q,by rwa [e],a₁.trans hs,?_,?_⟩
  · rw [History.displacement,a₁,a₂]; rfl
  · rw [III2.cost,a₃,a₄]; rfl

theorem film_mean (paths : Facts.{u}) {S : Scales} {v : ℝ → ℝ}
    (hv : III2.Speed.{u} v) (hS : S.Physical v)
    (hF : III2.FixedTails.{u} (v 0) S.B) (hM : III2.MeanLimit.{u} S v)
    {Q ξ : ℝ} (hQ : 0 ≤ Q) (hξ : 0 < ξ) :
    ∃ (m : ℕ) (θ A r₀ : ℝ), 1 ≤ m ∧ 0 < θ ∧ 0 < A ∧ S.t₀ ≤ r₀ ∧
      ∀ (ρ : Measure Film) [IsProbabilityMeasure ρ], MarkedClocks 1 ρ frames flags →
        ∀ (r : Time) (q : ℝ), r₀ ≤ r → |q| ≤ Q*S.u r →
          ∃ (l : ℝ) (d : Bool → Film → ℤ) (C : Bool → Film → ℝ), 0 ≤ l ∧ l ≤ 1 ∧
            (∀ i, Measurable (d i) ∧ AEMeasurable (C i) ρ ∧
              Integrable (fun f => Real.exp (θ*(|(d i f:ℝ)|/S.W r+|C i f|/S.B r))) ρ ∧
              ∫ f, Real.exp (θ*(|(d i f:ℝ)|/S.W r+|C i f|/S.B r)) ∂ρ ≤ A ∧
              ∀ᵐ f ∂ρ, Stacked (v 0) (m*r) 1 f 0 (d i f) (C i f)) ∧
            l*(∫ f, (d true f:ℝ) ∂ρ)+(1-l)*(∫ f, (d false f:ℝ) ∂ρ) = m*r*q ∧
            ∀ U ∈ upperBounds (Dual.values v q),
              l*(∫ f, C true f ∂ρ)+(1-l)*(∫ f, C false f ∂ρ) ≤ m*r*U+ξ*m*S.B r := by
  obtain ⟨m,hm₁,hm⟩ := given_mean.{u} paths hv hS hF hM hQ hξ
  obtain ⟨θ,A,r₀,hθ,hA,hr₀,h⟩ := hm m le_rfl
  refine ⟨m,θ,A,r₀,hm₁,hθ,hA,hr₀,fun ρ _ hc r q hr hq => ?_⟩
  let e : Film ≃ᵐ ULift.{u} Film := MeasurableEquiv.ulift.symm
  have hup : MeasurePreserving e ρ (ρ.map ULift.up) := ⟨e.measurable,rfl⟩
  have hprob : IsProbabilityMeasure (ρ.map (ULift.up.{u} : Film → _)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
  have hdown : MeasurePreserving (ULift.down.{u} : _ → Film) (ρ.map ULift.up) ρ := by
    refine ⟨measurable_down,?_⟩
    rw [Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  obtain ⟨l,D,C,hl₀,hl₁,hD,h₁,h₂⟩ := h (ULift.{u} Film) (ρ.map ULift.up)
    (frames ∘ ULift.down) (flags ∘ ULift.down) (Ring.Join.pull_marked hc hdown) r q hr hq
  let d : Bool → Film → ℤ := fun i f => ⌊(hD i).1.mk (D i) (e f)⌋
  have hb : ∀ i, ∀ᵐ f ∂ρ, (d i f:ℝ) = D i (e f) ∧
      Stacked (v 0) (m*r) 1 f 0 (d i f) (C i (e f)) := by
    intro i
    obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod (hD i).2.2.2.2.2.2).exists
    filter_upwards [hup.quasiMeasurePreserving.ae hx,
      hup.quasiMeasurePreserving.ae (hD i).1.ae_eq_mk] with f hf hf'
    obtain ⟨p,hp,h₃,h₄⟩ := hf
    have h₅ : d i f = p.displacement := by
      change ⌊(hD i).1.mk (D i) (e f)⌋ = _
      rw [← hf',← h₃,Int.floor_intCast]
    refine ⟨by rw [h₅]; exact h₃,?_⟩
    rw [h₅]
    have := stack_block (w := v 0) (t := m*r) (f := f) rfl (by push_cast; rfl) hp
    rwa [h₄] at this
  have hI : ∀ g : ULift.{u} Film → ℝ, ∫ f, g (e f) ∂ρ = ∫ ω, g ω ∂ρ.map ULift.up :=
    fun g => hup.integral_comp' g
  have hE : ∀ i, (fun f => Real.exp (θ*(|D i (e f)|/S.W r+|C i (e f)|/S.B r))) =ᵐ[ρ]
      fun f => Real.exp (θ*(|(d i f:ℝ)|/S.W r+|C i (e f)|/S.B r)) := fun i =>
    (hb i).mono fun f hf => by simp only [hf.1]
  have hd : ∀ i, ∫ f, (d i f:ℝ) ∂ρ = ∫ ω, D i ω ∂ρ.map ULift.up := fun i =>
    (integral_congr_ae ((hb i).mono fun f hf => hf.1)).trans (hI (D i))
  refine ⟨l,d,fun i f => C i (e f),hl₀,hl₁,fun i => ⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact ((hD i).1.measurable_mk.comp e.measurable).floor
  · exact (hD i).2.1.comp_quasiMeasurePreserving hup.quasiMeasurePreserving
  · exact (hup.integrable_comp_of_integrable (hD i).2.2.2.2.1).congr (hE i)
  · rw [← integral_congr_ae (hE i)]
    exact (hI fun ω => Real.exp (θ*(|D i ω|/S.W r+|C i ω|/S.B r))).trans_le (hD i).2.2.2.2.2.1
  · exact (hb i).mono fun f hf => hf.2
  · rw [hd,hd]; exact h₁
  · intro U hU
    rw [hI (C true),hI (C false)]
    exact h₂ U hU

end TetrominoDeposition.Sh.Crossing.Slab.III2.Panel
