/-
Le Chen. Unit A3 AffineCombination: one common probability for the
staircase strip test on any slab and integer spatial centre. The test set
`stairU` is a fixed measurable set of block-field tuples. On narrow tags the
`region`-based block fields agree with a fixed measurable slice of the slab
piece, so the event preimages are equal almost everywhere; tag-shifted slab
pieces have a common law by `X.kernel_shift_law`.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.StairLaw
public import TetrominoDeposition.Speed.AffineCombination.StairTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

def stairRewOK {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (v T loss0 : ℝ)
    (N : ℕ) (pos wts : ℕ → ℤ) (_lists : ℕ → List ℤ) : Prop :=
  -loss0 ≤ X.d * ((blkWts wts N : ℤ) : ℝ) - X.drift * T +
    v * ((pos 0 : ℝ) - (pos N : ℝ)) - T * X.speed v

def stairU (dP : Time) (rc : ℕ → ℤ) (W : ℝ) (N : ℕ)
    (RewOK : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → List ℤ) → Prop) :
    Set (Fin N → ClockField) :=
  {Fs | TupleGood dP rc W N RewOK Fs}

lemma stairU_meas (dP : Time) (rc : ℕ → ℤ) (W : ℝ) (N : ℕ)
    (RewOK : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → List ℤ) → Prop) :
    MeasurableSet (stairU dP rc W N RewOK) :=
  tupleGood_meas dP rc W N RewOK

lemma probReal_eq_of_mem_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S T : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ S ↔ ω ∈ T) :
    μ.real S = μ.real T := by
  have hm : S =ᵐ[μ] T := by
    filter_upwards [h] with ω hω
    exact hω
  exact congrArg ENNReal.toReal (measure_congr hm)

lemma blockFs_prob_eq_pe {Ω : Type*} [MeasurableSpace Ω]
    (X : Diagram Ω) (a_s T : ℝ) (z : ℤ) (off : ℕ → Time) (rc : ℕ → ℤ)
    (dP : Time) (W : ℝ) (N : ℕ) {ι₁ : Type} (c : ι₁ → ℕ → ℤ) (i : ι₁)
    (RewOK : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → List ℤ) → Prop)
    (hoff : ∀ k : Fin N, off k.val + dP ≤ X.physical T)
    (hc_eq : ∀ k : Fin N, c i k.val = rc k.val + z) :
    X.law.real (blockFs X (fun m => X.physical a_s + off m) dP c W N i ⁻¹'
        stairU dP rc W N RewOK) =
      X.law.real ((fun ω => pieceExtract off rc dP N
        (psField X a_s T z ω)) ⁻¹' stairU dP rc W N RewOK) := by
  have hU := stairU_meas dP rc W N RewOK
  apply probReal_eq_of_mem_ae
  have hae := blockFs_ae_pieceExtract X a_s T z off rc dP W N c i hoff hc_eq
  filter_upwards [hae] with ω hω
  constructor
  · intro hmem
    have hag : ∀ (k : Fin N) (y' : ℤ) (e : Bool), |(y' : ℝ)| ≤ W →
        ∀ t : Time, t ≤ dP →
          blockFs X (fun m => X.physical a_s + off m) dP c W N i ω k (y', e) t =
          pieceExtract off rc dP N (psField X a_s T z ω) k (y', e) t :=
      fun k y' e hy t _ => hω k (y', e) hy t
    exact (tupleGood_congr_narrow hag).mp hmem
  · intro hmem
    have hag : ∀ (k : Fin N) (y' : ℤ) (e : Bool), |(y' : ℝ)| ≤ W →
        ∀ t : Time, t ≤ dP →
          blockFs X (fun m => X.physical a_s + off m) dP c W N i ω k (y', e) t =
          pieceExtract off rc dP N (psField X a_s T z ω) k (y', e) t :=
      fun k y' e hy t _ => hω k (y', e) hy t
    exact (tupleGood_congr_narrow hag).mpr hmem

lemma pe_ps_prob_eq {Ω : Type*} [MeasurableSpace Ω]
    (X : Diagram Ω) (off : ℕ → Time) (rc : ℕ → ℤ) (dP : Time) (T : ℝ)
    (N : ℕ) (a₁ : ℝ) (z₁ : ℤ) (a₂ : ℝ) (z₂ : ℤ)
    {U : Set (Fin N → ClockField)} (hU : MeasurableSet U) :
    X.law.real ((fun ω => pieceExtract off rc dP N
        (psField X a₁ T z₁ ω)) ⁻¹' U) =
      X.law.real ((fun ω => pieceExtract off rc dP N
        (psField X a₂ T z₂ ω)) ⁻¹' U) := by
  have hID1 : IdentDistrib (fun ω => pieceExtract off rc dP N
      (psField X a₁ T z₁ ω)) (fun ω => pieceExtract off rc dP N (X.record T ω))
      X.law X.law := by
    have h := (psField_law X a₁ T z₁).comp (pieceExtract_meas off rc dP N)
    simpa only [Function.comp_def] using h
  have hID2 : IdentDistrib (fun ω => pieceExtract off rc dP N
      (psField X a₂ T z₂ ω)) (fun ω => pieceExtract off rc dP N (X.record T ω))
      X.law X.law := by
    have h := (psField_law X a₂ T z₂).comp (pieceExtract_meas off rc dP N)
    simpa only [Function.comp_def] using h
  have hID := hID1.trans hID2.symm
  exact congrArg ENNReal.toReal (hID.measure_mem_eq hU)

lemma blockFs_prob_const {Ω : Type*} [MeasurableSpace Ω]
    (X : Diagram Ω) (T : ℝ) (off : ℕ → Time) (rc : ℕ → ℤ) (dP : Time)
    (W : ℝ) (N : ℕ) (RewOK : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → List ℤ) → Prop)
    {ι₁ ι₂ : Type} {a₁ a₂ : ℝ} {z₁ z₂ : ℤ} {i₁ : ι₁} {i₂ : ι₂}
    {c₁ : ι₁ → ℕ → ℤ} {c₂ : ι₂ → ℕ → ℤ}
    (hoff : ∀ k : Fin N, off k.val + dP ≤ X.physical T)
    (hc₁ : ∀ k : Fin N, c₁ i₁ k.val = rc k.val + z₁)
    (hc₂ : ∀ k : Fin N, c₂ i₂ k.val = rc k.val + z₂) :
    X.law.real (blockFs X (fun m => X.physical a₁ + off m) dP c₁ W N i₁ ⁻¹'
        stairU dP rc W N RewOK) =
      X.law.real (blockFs X (fun m => X.physical a₂ + off m) dP c₂ W N i₂ ⁻¹'
        stairU dP rc W N RewOK) := by
  have hU := stairU_meas dP rc W N RewOK
  exact (blockFs_prob_eq_pe X a₁ T z₁ off rc dP W N c₁ i₁ RewOK hoff hc₁).trans
    ((pe_ps_prob_eq X off rc dP T N a₁ z₁ a₂ z₂ hU).trans
      (blockFs_prob_eq_pe X a₂ T z₂ off rc dP W N c₂ i₂ RewOK hoff hc₂).symm)

end A3
end Rays
end TetrominoDeposition.Speed
