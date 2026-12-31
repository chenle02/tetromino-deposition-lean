/-
Le Chen. Keep the joint two-record distance test and exhaust space. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CompareInputs
public import TetrominoDeposition.Shells.Interior.CompareTwo
public import TetrominoDeposition.Shells.Interior.CertSpace

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)

open Cell (Succeeds)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {a b : ℝ}

lemma GridData.joint (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (hab : a < b) (v r d w : ℝ) (n : ℕ) (J : Finset ℤ)
    {B : Set Cell.Copies}
    (hb : ReadsPair (fun X => ∃ p q, Spaced v a b r d w X.1 X.2 p q) B) :
    μ (commonTest (pairCert v a b r d w n J) (grid a b n J)) ≤ (μ.prod μ) B := by
  have := h.bits a b n J
  refine compare_two (A := pairCert v a b r d w n J) hc h.pres (h.meas _ _ _ _) (h.law hab n J) (fun _ hh => hh.1) hb.1 ?_
  have he := h.reg.and (h.exactness hab)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,Measure.quasiMeasurePreserving_snd.ae he]
    with ω hx hy c hh hi hj
  exact (hb.2 _ hx.1 hy.1).mpr
    (hh.2 _ _ hx.1 hy.1 ((hx.2 n).2 _) ((hy.2 n).2 _) hi hj)

lemma GridData.spacing (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (v : ℝ)
    (hm : ∀ {a b r d w : ℝ} {X : AxisZ}, a < b → RegularAxis X →
      (∃ p q, Spaced v a b r d w X X p q ∧ p.Apart q none) →
      ∀ᶠ n : ℕ in atTop, GridQuiet a b n X → GridExact a b n (certBox n) X →
        Succeeds true (pairCert v a b r d w n (certBox n)) (fun _ => grid a b n (certBox n) X)) :
    SpacingTransfer μ v := by
  intro a b hab r d w _ _
  obtain ⟨A,ha⟩ := apart_spaced_reads v a b r d w
  obtain ⟨B,hb⟩ := spaced_reads v a b r d w
  refine ⟨A,B,ha,hb,?_⟩
  let E := fun n => commonTest (pairCert v a b r d w n (certBox n)) (grid a b n (certBox n))
  refine Selected.patch_limit h.pres A ha.1 E (fun n => common_meas _ (h.meas _ _ _ _)) _
    (Eventually.of_forall fun n => h.joint hc hab v r d w n (certBox n) hb) ?_
  filter_upwards [h.reg,h.exactness hab] with ω hx he hw
  filter_upwards [hm hab hx ((ha.2 _ hx).mp hw)] with n hn
  exact hn (he n).1 ((he n).2 _)

end TetrominoDeposition.Shells.Interior
