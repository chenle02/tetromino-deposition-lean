/-
Le Chen. T:sh-order, I15a. Sorted experiments, translation and the sign of the bond.
Book, Chapter 20. The subtraction credits are at Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightFlatMixedTarget
public import TetrominoDeposition.Sh.UprightFlatMixedProofMass
public import TetrominoDeposition.Sh.UprightFlatMixedProofShift
public import TetrominoDeposition.Gaussian.FlatMixed.PriceSum

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.FlatSubtraction

open Graphical Gaussian Gaussian.FlatProof
open Shells.Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {H : Time} {A : Finset ℤ} {j : ℤ}

/-- The physical-time integral agrees with the full age integral
for a sorted left list. Both are in book units. -/
lemma sorted (hp : IntegratedPrice.{u}) (hm : PriceMass.{u})
    (hN : Clocks P N) (ht : 0 < H) (hA : A.Nonempty) (f : ℤ → ℝ)
    (hj : ∀ i ∈ A, i < j) (n a : ℝ) :
    let d : Cuts.Data := ⟨n, H, a, FlatSide.experiment A hA f j⟩
    Priced P N d ∧ x P N d = xj P N H A hA f j := by
  intro d
  have h := (hm Ω P N hN H ht A hA f j hj).2.2.2.2
  have e : x P N d = xj P N H A hA f j := h.2.symm
  exact ⟨⟨(hp Ω P N hN H ht A hA f j hj).1.trans_eq e.symm, h.1⟩, e⟩

def halfDiff (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ) (Y : Profile ℝ) : ℝ :=
  (1/2) * ((offered A hA f Y - Y (j+1)) ^ 2 - (offered A hA f Y - Y j) ^ 2)

/-- Express B1 on one sample of the normalized field. -/
lemma price (hp : IntegratedPrice.{u}) (hm : PriceMass.{u})
    (hN : Clocks P N) (ht : 0 < H) (hA : A.Nonempty) (f : ℤ → ℝ)
    (hj : ∀ i ∈ A, i < j) :
    Integrable (fun ω => halfDiff A hA f j (prof N H ω)) P ∧
      xj P N H A hA f j = ∫ ω, halfDiff A hA f j (prof N H ω) ∂P := by
  have eq := (hp Ω P N hN H ht A hA f j hj).2
  obtain ⟨hi,hk,_⟩ := hm Ω P N hN H ht A hA f j hj
  have ae : (fun ω => (1/2:ℝ) * ((flatGap N H A hA f (j+1) ω)^2 -
      (flatGap N H A hA f j ω)^2)) =ᵐ[P] fun ω => halfDiff A hA f j (prof N H ω) := by
    filter_upwards [to_book hN H] with ω he
    change halfDiff A hA f j (scaled N H ω) = _
    rw [he]
  refine ⟨(half_sq_diff_int hk hi).congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_const_mul, integral_sub hk hi, ← eq]
  ring

/-- Translate a sorted experiment by −t. Translation acts on the
joint score field, so both prices see the same adjacent sites. -/
lemma translate_price (hp : IntegratedPrice.{u}) (hm : PriceMass.{u})
    (hN : Clocks P N) (ht : 0 < H) (hA : A.Nonempty) (f : ℤ → ℝ)
    (hj : ∀ i ∈ A, i < j) (t : ℤ) :
    xj P N H (A.image (fun i => i-t)) (hA.image _) (fun i => f (i+t)) (j-t) =
      xj P N H A hA f j := by
  have hj' : ∀ i ∈ A.image (fun i => i-t), i < j-t := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact sub_lt_sub_right (hj k hk) _
  rw [(price hp hm hN ht (hA.image _) (fun i => f (i+t)) hj').2, (price hp hm hN ht hA f hj).2]
  have e := ((stationarity hN H t).comp
    (psi_meas (hA.image (fun i => i-t)) (fun i => f (i+t)) (j-t))).integral_eq
  unfold halfDiff
  simp only [Function.comp_def, sub_add_cancel,
    show j-t+1+t = j+1 by omega] at e
  refine e.symm.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_))
  dsimp only
  rw [offered_shift_image A hA f t (prof N H ω)]

/-- Singleton minus list has the forward bond sign. The same clock
sample appears in both factors after cancellation of the squares. -/
lemma subtract_price (hp : IntegratedPrice.{u}) (hm : PriceMass.{u})
    (hN : Clocks P N) (ht : 0 < H) (hA : A.Nonempty) (f : ℤ → ℝ)
    (hj : ∀ i ∈ A, i < j) (hj₀ : 0 < j) {B : ℝ}
    (bound : |xj P N H {0} (Finset.singleton_nonempty 0) (fun _ => 0) j -
      xj P N H A hA f j| ≤ B) : Subtraction P N H A hA f j B := by
  obtain ⟨hi,he⟩ := price hp hm hN ht hA f hj
  obtain ⟨hi₀,he₀⟩ := price hp hm hN ht (Finset.singleton_nonempty 0)
    (fun _ => 0) (j := j) (by simpa)
  unfold Subtraction
  intro F Z D
  have eq : (fun ω => halfDiff {0} (Finset.singleton_nonempty 0) (fun _ => 0) j (prof N H ω)
      - halfDiff A hA f j (prof N H ω)) = Z := by
    funext ω
    change _ = (offered A hA f (prof N H ω) - prof N H ω 0) *
      (prof N H ω (j+1) - prof N H ω j)
    rw [halfDiff, halfDiff, offered_singleton_zero]
    ring
  refine ⟨eq ▸ hi₀.sub hi, ?_, bound⟩
  unfold D
  rw [he₀, he, ← integral_sub hi₀ hi, eq]

end TetrominoDeposition.Sh.Upright.FlatSubtraction
