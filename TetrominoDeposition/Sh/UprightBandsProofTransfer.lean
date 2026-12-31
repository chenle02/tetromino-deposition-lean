/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Transfer the
finite comparison to the product law of two half-line records. Adapted from Shells.Interior,
CompareCrossings, BandProof.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofReplay
public import TetrominoDeposition.Shells.Interior.BandProof
public import TetrominoDeposition.Cell.CertificateClosure
public import TetrominoDeposition.Sh.UprightSlabCostsProofWorld

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)

open Cell (Succeeds)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {a b : ℝ}

lemma many (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (hab : a < b) (v d : ℝ) (k n : ℕ) (J : Finset ℤ)
    {B : Set AxisZ} (hb : Reads (fun X => ∃ p, BoxCrossing v a b d (J : Set ℤ) X p) B) :
    μ (commonTest (manyCert v a b d k n J) (grid a b n J)) ≤ (μ B)^k := by
  have := h.bits a b n J
  refine compare_power (A := manyCert v a b d k n J) hc h.pres (h.meas _ _ _ _) (h.law hab n J) (fun _ hh => hh.1) hb.1 ?_
  filter_upwards [h.reg,h.exactness hab] with ω hx he c hh i hi
  exact (hb.2 _ hx).mpr (hh.2 i _ hx ((he n).2 J) hi)

lemma crossings (h : GridData P f μ) (hc : Cell.CertificateComparison)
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
    (Eventually.of_forall fun n => many h hc hab v d k n K hb') ?_
  filter_upwards [h.reg,h.exactness hab] with ω hx he' hw
  have hh : ManyCrossings v a b d (K : Set ℤ) k (f ω) := by
    rw [he]
    exact (ha.2 _ hx).mp hw
  filter_upwards [hm hab hx hh] with n hn
  exact hn (he' n).1 ((he' n).2 _)

open Sh (full)
open Sh.Upright
open Graphical (Counts Clocks)

universe u

/-- The observation map in UnderClocks, with both copies on the
original space. All cuts below use this same realization. -/
def law {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) :=
  let Q := P.map (Cell.stored N (fun _ => full))
  Q.prod Q

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma grids (hn : Clocks P N) : GridData (P.prod P) (Slab.two N) (law P N) := by
  have hcl : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  have hm := Cell.stored_meas hcl
  exact {
    pres := ⟨hm.prodMap hm,(Measure.map_prod_map P P hm hm).symm⟩
    reg := (Slab.model hn).regular
    meas := grid_meas
    law := fun hab n J => grid_law hcl hab n J
    exactness := fun hab => grid_exact hcl hab }

lemma transport (hn : Clocks P N) {A : Set AxisZ} (hA : MeasurableSet A) :
    (law P N).real A = (P.prod P).real {ω | Slab.two N ω ∈ A} := by
  have h := (grids hn).pres
  rw [← h.map_eq, map_measureReal_apply h.measurable hA]
  rfl

theorem comparison (hn : Clocks P N) (v : ℝ) : CrossingTransfer (law P N) v :=
  crossings (grids hn) Cell.certificateComparison v (fun hab hx hm => many_cert_fine hab hx hm)

end TetrominoDeposition.Shells.Interior.BarBand
