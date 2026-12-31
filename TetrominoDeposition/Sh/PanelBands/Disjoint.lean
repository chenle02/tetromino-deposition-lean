/-
Le Chen. Square V.3. Compare separated square paths to independent copies on every fine mesh.
Book, Chapter 20. Adapted from Shells.Interior.{CertMany, CompareCrossings} for the square
payoff.
-/
module

public import TetrominoDeposition.Sh.PanelBands.Place
public import TetrominoDeposition.Sh.PanelBands.Box
public import TetrominoDeposition.Shells.Interior.CompareInputs
public import TetrominoDeposition.Shells.Interior.CertRelation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.PanelBands

open Cell (AxisZ)
open Shells Shells.Interior

open Diameter (Script)
open Graphical (test_exists test_forall test_imp test_const)

lemma many_crossing_reads (v a b d : ℝ) (J : Set ℤ) (k : ℕ) :
    ∃ A, Reads (ManyCrossings v a b d J k) A := by
  let S (X : AxisZ) (i : Fin k → Script) :=
    (∀ j, X ∈ boxSet v a b d J (i j)) ∧
    ∀ j l, j ≠ l → SiteTest (· ≠ ·) a (scriptBand a b (i j) X) (scriptBand a b (i l) X)
  have hm (i : Fin k → Script) : MeasurableSet {X | S X i} :=
    (test_forall fun j => boxSet_meas v a b d J (i j)).inter
      (test_forall fun j => test_forall fun l => test_imp (test_const (j ≠ l))
        (siteTest_meas measurable_id measurable_id (· ≠ ·) a b (i j) (i l)))
  refine ⟨{X | ∃ i, S X i},test_exists hm,fun X hX => ⟨?_,?_⟩⟩
  · rintro ⟨i,hb,hs⟩
    have hp (j : Fin k) := boxSet_sound hX (hb j)
    exact ⟨_,hp,fun j l hjl =>
      (siteTest_apart (hp j).1.1 (hp l).1.1).mp (hs j l hjl)⟩
  · rintro ⟨p,hp,ha⟩
    choose i hi he using fun j => (boxCrossing_iff hX).mp (hp j)
    refine ⟨i,hi,fun j l hjl => ?_⟩
    rw [he,he]
    exact (siteTest_apart (hp j).1.1 (hp l).1.1).mpr (ha hjl)

open Cell (Succeeds)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {a b : ℝ}

lemma many_le (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (hab : a < b) (v d : ℝ) (k n : ℕ) (J : Finset ℤ)
    {B : Set AxisZ} (hb : Reads (fun X => ∃ p, BoxCrossing v a b d (J : Set ℤ) X p) B) :
    μ (commonTest (manyCert v a b d k n J) (grid a b n J)) ≤ (μ B)^k := by
  have := h.bits a b n J
  refine compare_power (A := manyCert v a b d k n J) hc h.pres (h.meas _ _ _ _) (h.law hab n J) (fun _ hh => hh.1) hb.1 ?_
  filter_upwards [h.reg,h.exactness hab] with ω hx he c hh i hi
  exact (hb.2 _ hx).mpr (hh.2 i _ hx ((he n).2 J) hi)

lemma crossings (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (v : ℝ) :
    ∀ a b : ℝ, a < b → ∀ (J : Set ℤ), J.Finite → ∀ (d : ℝ) (k : ℕ), 0 < k →
    ∃ A B, Reads (ManyCrossings v a b d J k) A ∧
      Reads (fun X => ∃ p, BoxCrossing v a b d J X p) B ∧ μ A ≤ (μ B) ^ k := by
  intro a b hab J hJ d k _
  obtain ⟨A,ha⟩ := many_crossing_reads v a b d J k
  obtain ⟨B,hb⟩ := box_crossing_reads v a b d J
  refine ⟨A,B,ha,hb,?_⟩
  let K := hJ.toFinset
  have he : (K : Set ℤ) = J := hJ.coe_toFinset
  have hb' : Reads (fun X => ∃ p, BoxCrossing v a b d (K : Set ℤ) X p) B := by rwa [he]
  let E := fun n => commonTest (manyCert v a b d k n K) (grid a b n K)
  refine Selected.patch_limit h.pres A ha.1 E
    (fun n => common_meas _ (h.meas _ _ _ _)) _
    (Eventually.of_forall fun n => many_le h hc hab v d k n K hb') ?_
  filter_upwards [h.reg,h.exactness hab] with ω hx he' hw
  have hh : ManyCrossings v a b d (K : Set ℤ) k (f ω) := by
    rw [he]
    exact (ha.2 _ hx).mp hw
  filter_upwards [many_cert_fine hab hx hh] with n hn
  exact hn (he' n).1 ((he' n).2 _)

end TetrominoDeposition.Sh.PanelBands
