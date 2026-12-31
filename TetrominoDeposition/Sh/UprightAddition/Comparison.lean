/-
Le Chen. T:sh-order, I11c. Two distinct launch sets cost at most the square of one success
probability. Book, Chapter 20. Adapts Shells.Transfers.FreeBound and Proof.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Readers
public import TetrominoDeposition.Sh.UprightAddition.Threshold
public import TetrominoDeposition.Sh.UprightAddition.Certificates

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Interior
variable {A : Payment}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {v a b r x w y : ℝ} {i j : ℤ} {F B : Set AxisZ}

lemma use_compare (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (hs : SpatialLaw μ) (hab : a < b)
    (hb : Reads (fun X => ∃ p, High A v a b r w y X p) B) (i j : ℤ) (n : ℕ) :
    μ (commonTest (freeCert A v a b r w (y+i) (y+j) n) (grid a b n (certBox n))) ≤ (μ B)^2 := by
  have := h.probability
  have := h.bits a b n (certBox n)
  let E := (shiftAxis i ⁻¹' B) ×ˢ (shiftAxis j ⁻¹' B)
  have hm : MeasurableSet E :=
    (hb.1.preimage (hs i).measurable).prod (hb.1.preimage (hs j).measurable)
  have he : (μ.prod μ) E = (μ B)^2 := by
    rw [Measure.prod_prod,(hs i).measure_preimage hb.1.nullMeasurableSet,
      (hs j).measure_preimage hb.1.nullMeasurableSet,sq]
  rw [← he]
  refine compare_two (A := freeCert A v a b r w (y+i) (y+j) n) hc h.pres
    (h.meas _ _ _ _) (h.law hab n _) (fun _ hh => hh.1) hm ?_
  have hu := h.reg.and (h.exactness hab)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,Measure.quasiMeasurePreserving_snd.ae hu]
    with ω hx hy c hh hi hj
  exact ⟨(hb.2 _ (shift_regular hx.1 i)).mpr ((success_shift i).mpr
    (hh.2.1 _ hx.1 ((hx.2 n).2 _) hi)),(hb.2 _ (shift_regular hy.1 j)).mpr
    ((success_shift j).mpr (hh.2.2 _ hy.1 ((hy.2 n).2 _) hj))⟩

lemma lower_level (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (hs : SpatialLaw μ) (hab : a < b) (hv : 0 ≤ v) (hx : 0 < x) (hw : w < x)
    (ha : Reads (Separate A v a b r x (y+i) (y+j)) F)
    (hb : Reads (fun X => ∃ p, High A v a b r w y X p) B) :
    μ F ≤ (μ B)^2 := by
  let E := fun n => commonTest (freeCert A v a b r w (y+i) (y+j) n) (grid a b n (certBox n))
  refine Selected.patch_limit h.pres F ha.1 E (fun n => common_meas _ (h.meas _ _ _ _)) _
    (Eventually.of_forall fun n => use_compare h hc hs hab hb i j n) ?_
  filter_upwards [h.reg,h.exactness hab] with ω hX he hd
  filter_upwards [free_fine hab hv hx hw hX ((ha.2 _ hX).mp hd)] with n hn
  exact hn (he n).1 ((he n).2 _)

lemma uses (A : Payment) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure AxisZ} {f : Ω → AxisZ} {v : ℝ} (h : GridData P f μ)
    (hc : Cell.CertificateComparison) (hs : SpatialLaw μ) (hv : 0 ≤ v) :
    Comparison A μ v := by
  intro a b hab r x y _ hx
  obtain ⟨B,hb⟩ := success_reads A (a := a) (b := b) (r := r) (y := y) hv hx
  refine ⟨B,hb,?_⟩
  intro i j
  obtain ⟨F,ha⟩ := two_uses_reads A (a := a) (b := b) (r := r) (y := y+i) (z := y+j) hv hx
  refine ⟨F,ha,score_limit h hv hx hb (μ F) ?_⟩
  intro w hw hwx
  obtain ⟨D,hd⟩ := success_reads A (a := a) (b := b) (r := r) (y := y) hv hw
  exact ⟨D,hd,lower_level h hc hs hab hv hx hwx ha hd⟩

end TetrominoDeposition.Sh.A3
