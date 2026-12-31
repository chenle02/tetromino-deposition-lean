/-
Le Chen. The change, its density, the input event and the set of successes, for one place
of the strip and one scale, from the boxes and their events. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Boxed
public import TetrominoDeposition.Shells.Lines.Realized
public import TetrominoDeposition.Shells.Lines.Right
public import TetrominoDeposition.Shells.Lines.RightMeas
public import TetrominoDeposition.Shells.Lines.Success
public import TetrominoDeposition.Shells.Lines.Systems
public import TetrominoDeposition.Shells.Lines.Single

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)
open Variables (Scales)
open Insertion

universe v

variable {I : Type} [Fintype I]

/-- The density of a collection when each box has inverse mass at most B. -/
theorem density_le {f : I → ℝ≥0∞} {B : ℝ} (hB : 1 ≤ B) (h : ∀ i, (f i)⁻¹ ≤ ENNReal.ofReal B)
    (J : Finset I) : (∏ i ∈ J, f i)⁻¹ ≤ ENNReal.ofReal (B^Fintype.card I) := by
  have h₁ : ∀ i ∈ J, (ENNReal.ofReal B)⁻¹ ≤ f i := fun i _ => by
    rw [← inv_inv (f i)]
    exact ENNReal.inv_le_inv.mpr (h i)
  have h₂ : (ENNReal.ofReal B)⁻¹^J.card ≤ ∏ i ∈ J, f i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod h₁
  have h₃ : (1:ℝ≥0∞) ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hB
  calc (∏ i ∈ J, f i)⁻¹ ≤ ((ENNReal.ofReal B)⁻¹^J.card)⁻¹ := ENNReal.inv_le_inv.mpr h₂
    _ = ENNReal.ofReal B^J.card := by rw [ENNReal.inv_pow,inv_inv]
    _ ≤ ENNReal.ofReal B^Fintype.card I := pow_le_pow_right₀ h₃ (Finset.card_le_univ J)
    _ = _ := (ENNReal.ofReal_pow (by linarith) _).symm

/-- The clocks with good old estimates and no launch at the panel faces. -/
def calm (read : Reader) (a s : ℝ) (K : ℕ) (O : Set AxisZ) : Set Clock :=
  {X | X.1 ∈ O ∧ ∀ n : Fin (K+1), Still read (a+((n:ℕ):ℝ)*s) X.1}

variable {read : Reader} {a s : ℝ} {K : ℕ} {O : Set AxisZ}

theorem calm_meas (he : Extraction read) (hO : MeasurableSet O) :
    MeasurableSet (calm read a s K O) := by
  have : calm read a s K O = Subtype.val ⁻¹' (O ∩ ⋂ n : Fin (K+1),
      {X | Still read (a+((n:ℕ):ℝ)*s) X}) := by
    ext X; simp [calm]
  rw [this]
  exact measurable_subtypeVal (hO.inter (.iInter fun n => still_meas he _))

theorem calm_agree (he : Extraction read) (hs : 0 ≤ s) {hi : ℝ} (hh : a+K*s = hi)
    (hO : (Region.mk a hi univ).Local (fun X => X ∈ O)) {X Y : Clock}
    (h : Agree (Region.mk a hi univ) X.1 Y.1) :
    X ∈ calm read a s K O ↔ Y ∈ calm read a s K O := by
  refine and_congr (Iff.of_eq (hO _ _ X.2 Y.2 h)) (forall_congr' fun n => Iff.of_eq ?_)
  refine still_local he ⟨?_,?_⟩ _ _ X.2 Y.2 h
  · have : 0 ≤ ((n:ℕ):ℝ)*s := by positivity
    linarith
  · have : ((n:ℕ):ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ n.isLt
    have := mul_le_mul_of_nonneg_right this hs
    linarith

theorem calm_prob {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (hf : Measurable f)
    (hq : ∀ b, ∀ᵐ ω ∂P, RegularAxis (f ω) ∧ ∀ z, ¬ Launch (f ω) b z) (he : Extraction read)
    (hO : MeasurableSet O) {ι : Type} {Θ : Measure (ι → Clock)} {i : ι}
    (hm : Θ.map (fun Z => (Z i).1) = P.map f) :
    Θ.real {Z | Z i ∉ calm read a s K O} ≤ P.real {ω | f ω ∉ O} := by
  let D : Set AxisZ := (O ∩ ⋂ n : Fin (K+1), {X | Still read (a+((n:ℕ):ℝ)*s) X})ᶜ
  have hD : MeasurableSet D := (hO.inter (.iInter fun n => still_meas he _)).compl
  have hv : Measurable (fun Z : ι → Clock => (Z i).1) :=
    measurable_subtypeVal.comp (measurable_pi_apply i)
  have h₁ : {Z : ι → Clock | Z i ∉ calm read a s K O} = (fun Z => (Z i).1) ⁻¹' D := by
    ext Z; simp [calm,D,imp_iff_not_or]
  have h₂ : Θ {Z : ι → Clock | Z i ∉ calm read a s K O} = P (f ⁻¹' D) := by
    rw [h₁,← Measure.map_apply hv hD,hm,Measure.map_apply hf hD]
  have h₃ : P (f ⁻¹' D) ≤ P {ω | f ω ∉ O} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_all_iff.mpr fun n : Fin (K+1) => hq (a+((n:ℕ):ℝ)*s)] with ω h hω ho
    exact hω ⟨ho,mem_iInter.mpr fun n => (still_iff he (h n).1).mpr (h n).2⟩
  rw [Measure.real,h₂]
  exact ENNReal.toReal_mono (by finiteness) h₃

end TetrominoDeposition.Shells.Lines
