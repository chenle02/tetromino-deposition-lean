/-
Le Chen. T:sh-order, I13e–g. D1. Clock law and deterministic faces at full interaction.
Book, Chapter 20. Adapts Sh.AnchorCrossings.ClockSupply.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Comparison
public import TetrominoDeposition.Shells.Lines.Shared
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Mix.PathSumCount

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal

open Insertion (reader reader_extract)
open Graphical (Counts Clocks)

def Quiet (μ : Measure AxisZ) : Prop :=
  ∀ t : ℝ, ∀ᵐ X ∂μ, Lines.Still reader t X

theorem clock_supply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} (h : Clocks P N) :
    let Q := P.map (fun ω => Cell.storeField (Cell.fieldOf (N ω) full))
    IsProbabilityMeasure (Q.prod Q) ∧ Diameter.ClockLaw (Q.prod Q) ∧ Quiet (Q.prod Q) := by
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks h
  let f := Cell.stored N (fun _ => full)
  have hs : Measurable f := Cell.stored_meas hm
  change IsProbabilityMeasure ((P.map f).prod (P.map f)) ∧ _
  have he : (P.map f).prod (P.map f) = (P.prod P).map (Prod.map f f) :=
    Measure.map_prod_map P P hs hs
  suffices IsProbabilityMeasure ((P.map f).prod (P.map f)) ∧
      Diameter.ClockLaw ((P.map f).prod (P.map f)) ∧ Quiet ((P.map f).prod (P.map f)) from this
  rw [he]
  refine ⟨(Measure.isProbabilityMeasure_map_iff (hs.prodMap hs).aemeasurable).mpr inferInstance,
    clockLawSupply axisShift 1 Ω P N _ hm,fun t => ?_⟩
  apply (ae_map_iff (hs.prodMap hs).aemeasurable (Lines.still_meas reader_extract t)).mpr
  filter_upwards [AxisShift.quiet_pair hm t] with w hw
  exact (Lines.still_iff reader_extract hw.1).mpr hw.2

def Marked (a b : ℝ) (X : AxisZ) : Prop :=
  ∀ t ∈ Icc a b, ∀ z, Launch X t z → z.2 = true

def SlabLaw (μ : Measure AxisZ) (S : Scales) (v : ℝ) (Φ : ℝ → ℝ → ℝ)
    (q C : ℝ) (k : ℕ) : Prop :=
  ∀ T : ℝ, S.t₀ ≤ T → ∀ a : ℝ, ∀ y : ℤ, ∀ u : ℝ, 1 ≤ u →
    ∃ E : Set AxisZ, MeasurableSet E ∧ (Region.mk a (a+T) univ).Local (fun X => X ∈ E) ∧
      μ.real Eᶜ ≤ C * Real.exp (-u) ∧
      ∀ X, RegularAxis X → (∀ z, ¬ Launch X a z ∧ ¬ Launch X (a+T) z) → X ∈ E →
        Marked a (a+T) X ∧ Parts.Comparison S v Φ q C k a T y u X

/-- Include both face tests in each slab event, at no loss. -/
theorem SlabLaw.test {μ : Measure AxisZ} [IsProbabilityMeasure μ] {S : Scales}
    {Φ : ℝ → ℝ → ℝ} {v q C u a T : ℝ} {k : ℕ}
    (h : SlabLaw μ S v Φ q C k) (hq : Quiet μ)
    (ht : S.t₀ ≤ T) (ht' : 0 ≤ T) (y : ℤ) (hu : 1 ≤ u) :
    ∃ E : Set AxisZ, MeasurableSet E ∧ (Region.mk a (a+T) univ).Local (fun X => X ∈ E) ∧
      μ.real Eᶜ ≤ C * Real.exp (-u) ∧
      ∀ X, RegularAxis X → X ∈ E → (∀ z, ¬ Launch X a z ∧ ¬ Launch X (a+T) z) ∧
        Marked a (a+T) X ∧ Parts.Comparison S v Φ q C k a T y u X := by
  obtain ⟨E,hm,hl,hp,hc⟩ := h T ht a y u hu
  let U (t : ℝ) := {X | Lines.Still reader t X}
  have still (t : ℝ) (ht : t ∈ Icc a (a+T)) :
      (Region.mk a (a+T) univ).Local (fun X => X ∈ U t) := by
    intro X Y hx hy he
    apply propext
    change Lines.Still reader t X ↔ Lines.Still reader t Y
    rw [Lines.still_iff reader_extract hx,Lines.still_iff reader_extract hy]
    exact forall_congr' fun z => not_congr (he t ht z trivial)
  have h₀ := le_add_of_nonneg_right (a := a) ht'
  refine ⟨E ∩ (U a ∩ U (a+T)), hm.inter ((Lines.still_meas reader_extract a).inter
    (Lines.still_meas reader_extract (a+T))),?_,?_,?_⟩
  · intro X Y hx hy he
    simp only [mem_inter_iff,hl X Y hx hy he,still a ⟨le_rfl,h₀⟩ X Y hx hy he,
      still (a+T) ⟨h₀,le_rfl⟩ X Y hx hy he]
  · refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hp
    filter_upwards [hq a,hq (a+T)] with X h₁ h₂ hX hXE
    exact hX ⟨hXE,h₁,h₂⟩
  · rintro X hx ⟨hX,h₁,h₂⟩
    have hf := fun z => And.intro ((Lines.still_iff reader_extract hx).mp h₁ z)
      ((Lines.still_iff reader_extract hx).mp h₂ z)
    exact ⟨hf,hc X hx hf hX⟩

end TetrominoDeposition.Sh.Upright.Crossing
