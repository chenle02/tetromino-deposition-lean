/- Le Chen. V.3. Compare the whole event before exhausting space. Book, Chapters 16 and 20.
Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.Replay
public import TetrominoDeposition.Shells.Interior.CompareTwo
public import TetrominoDeposition.Shells.Interior.CompareInputs

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

open Cell (Succeeds)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {a b : ℝ}

lemma compare_mesh (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (hab : a < b) (v r d w : ℝ) (n : ℕ) (J : Finset ℤ)
    {B : Set Cell.Copies}
    (hb : ReadsPair (fun X => ∃ p q, SpacedPair v a b r d w X.1 X.2 p q) B) :
    μ (commonTest (requests v a b r d w n J) (grid a b n J)) ≤ (μ.prod μ) B := by
  have := h.bits a b n J
  refine compare_two (A := requests v a b r d w n J) hc h.pres (h.meas _ _ _ _)
    (h.law hab n J) (fun _ hh => hh.1) hb.1 ?_
  have he := h.reg.and (h.exactness hab)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,Measure.quasiMeasurePreserving_snd.ae he]
    with ω hx hy c hh hi hj
  exact (hb.2 _ hx.1 hy.1).mpr
    (hh.2 _ _ hx.1 hy.1 ((hx.2 n).2 _) ((hy.2 n).2 _) hi hj)

lemma comparison (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (v : ℝ) : ComparePairs μ v := by
  intro a b hab r d w _ _
  obtain ⟨A,ha⟩ := disjoint_reads v a b r d w
  obtain ⟨B,hb⟩ := independent_reads v a b r d w
  refine ⟨A,B,ha,hb,?_⟩
  let E := fun n => commonTest (requests v a b r d w n (certBox n)) (grid a b n (certBox n))
  refine Selected.patch_limit h.pres A ha.1 E (fun n => common_meas _ (h.meas _ _ _ _)) _
    (Eventually.of_forall fun n => compare_mesh h hc hab v r d w n (certBox n) hb) ?_
  filter_upwards [h.reg,h.exactness hab] with ω hx he hw
  filter_upwards [requests_fine hab hx ((ha.2 _ hx).mp hw)] with n hn
  exact hn (he n).1 ((he n).2 _)

end TetrominoDeposition.Sh.SquareClose
