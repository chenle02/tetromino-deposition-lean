/-
Le Chen. Independent input with finite mean range on a second probability space. Book
L:rc-apart, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Apart.Flat
public import TetrominoDeposition.Ring.Apart.Tails
public import TetrominoDeposition.Ring.Apart.Integrable
public import TetrominoDeposition.Ring.SpreadClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Separation

open Graphical Lift

attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {L : ℕ} [NeZero L] {S : Type*} [MeasurableSpace S] {Q : Measure S}
    [IsProbabilityMeasure Q] {h : S → Surface L} {w : S → List (Letter L)}

/-- Work with preimages of measurable sets in the two target spaces.
The random variables themselves may be only a.e. measurable. -/
lemma with_input {x y : ZMod L} {u a η : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hw : 8/10 * η ≤ Q.real (w ⁻¹' separated x y u a))
    (hi : IndepFun h w Q) (hz : Integrable (fun ξ => peak (h ξ) - low (h ξ)) Q)
    (hm : 10 * (∫ ξ, peak (h ξ) - low (h ξ) ∂Q) ≤ a) :
    let U := {p : Surface L | peak p - low p ≤ a}
    7/10 * η ≤ Q.real (h ⁻¹' U ∩ w ⁻¹' separated x y u a) := by
  intro U
  have hu : 9/10 ≤ Q.real (h ⁻¹' U) :=
    small ha (fun ξ => sub_nonneg.mpr ((low_le (h ξ) x).trans (le_peak (h ξ) x))) hz hm
  have mu : MeasurableSet U :=
    measurableSet_le (measurable_peak.sub measurable_low) measurable_const
  have eq := hi.measure_inter_preimage_eq_mul U (separated x y u a) mu
    (to_countable _).measurableSet
  rw [measureReal_def,eq,ENNReal.toReal_mul]
  refine le_trans ?_ (mul_le_mul hu hw (by positivity) measureReal_nonneg)
  linarith only [hη]

lemma transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {r : Time}
    {x y : ZMod L} {u a η : ℝ} (hclk : MarkedClocks α P N M) (hL : 6 ≤ L)
    (ha : 0 < a) (hη : 0 < η)
    (hf : 8/10 * η ≤ P.real ((fun ω => word L (N ω) (M ω) r) ⁻¹' separated x y u a))
    (hw : IdentDistrib w (fun ω => word L (N ω) (M ω) r) Q P)
    (hh : AEMeasurable h Q) (hi : IndepFun h w Q)
    (hz : Integrable (fun ξ => peak (h ξ) - low (h ξ)) Q)
    (hm : 10 * (∫ ξ, peak (h ξ) - low (h ξ) ∂Q) ≤ a) :
    let D := fun ξ => |run (w ξ) (h ξ) x - run (w ξ) (h ξ) y|
    Integrable D Q ∧ 7/10 * η * a ≤ ∫ ξ, D ξ ∂Q := by
  intro D
  have hd : Integrable D Q := distance_integrable hclk hL hw hh hz x y
  refine ⟨hd,?_⟩
  have eq := hw.measure_mem_eq (to_countable (separated x y u a)).measurableSet
  have hb : 8/10 * η ≤ Q.real (w ⁻¹' separated x y u a) :=
    hf.trans_eq (congrArg ENNReal.toReal eq.symm)
  rw [mul_comm _ a]
  refine (mul_le_mul_of_nonneg_left ((with_input ha hη hb hi hz hm).trans ?_) ha.le).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hd a)
  apply ENNReal.toReal_mono (measure_ne_top Q _)
  apply measure_mono_ae
  filter_upwards [fits_of_law hL hw] with ξ fit
  rintro ⟨range,hx,hy⟩
  exact gap fit (h ξ) hx hy range

end TetrominoDeposition.Ring.Separation
