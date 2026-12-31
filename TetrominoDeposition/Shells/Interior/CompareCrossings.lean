/-
Le Chen. Power comparison and passage to the continuum in one box. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CompareInputs
public import TetrominoDeposition.Shells.Interior.CertMany

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)

open Cell (Succeeds)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {a b : ℝ}

lemma GridData.many (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (hab : a < b) (v d : ℝ) (k n : ℕ) (J : Finset ℤ)
    {B : Set AxisZ} (hb : Reads (fun X => ∃ p, BoxCrossing v a b d (J : Set ℤ) X p) B) :
    μ (commonTest (manyCert v a b d k n J) (grid a b n J)) ≤ (μ B)^k := by
  have := h.bits a b n J
  refine compare_power (A := manyCert v a b d k n J) hc h.pres (h.meas _ _ _ _) (h.law hab n J) (fun _ hh => hh.1) hb.1 ?_
  filter_upwards [h.reg,h.exactness hab] with ω hx he c hh i hi
  exact (hb.2 _ hx).mpr (hh.2 i _ hx ((he n).2 J) hi)

lemma GridData.crossings (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (v : ℝ)
    (hm : ∀ {a b d : ℝ} {k : ℕ} {J : Finset ℤ} {X : AxisZ},
      a < b → RegularAxis X → ManyCrossings v a b d (J : Set ℤ) k X →
      ∀ᶠ n : ℕ in atTop, GridQuiet a b n X → GridExact a b n J X →
        Succeeds true (manyCert v a b d k n J) (fun _ => grid a b n J X)) :
    CrossingTransfer μ v := by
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
    (Eventually.of_forall fun n => h.many hc hab v d k n K hb') ?_
  filter_upwards [h.reg,h.exactness hab] with ω hx he' hw
  have hh : ManyCrossings v a b d (K : Set ℤ) k (f ω) := by
    rw [he]
    exact (ha.2 _ hx).mp hw
  filter_upwards [hm hab hx hh] with n hn
  exact hn (he' n).1 ((he' n).2 _)

end TetrominoDeposition.Shells.Interior
