/- Le Chen. I12b sharp. The two visits may be at either layer. See Exchange.CutsRead. -/
module

public import TetrominoDeposition.Sh.UprightCutCount.Local
public import TetrominoDeposition.Sh.UprightCountProofReadAfter

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts.B2

open Shells Shells.Count
open Exchange Exchange.Moments
open Graphical (Clocks Counts Time)
open Cell (AxisZ)
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

open Variables (indices radius)

/-- Keep disjointness strictly below the left end. In particular a visit
at the pre-ring layer at the left endpoint is allowed. -/
def Hit (N β ℓ : ℝ) (i x : ℤ) (L : Lists) (X : AxisZ) : Prop :=
  ∃ q : Bool → History, Count.Early ((i:ℝ)-1) (q false) (q true) ∧
    ∀ j, Counting.Near N X L.rewards j β (q j) ∧ Visit 1 (ℓ/4) (i,x) (q j)

lemma hit_reads (N β ℓ : ℝ) (i x : ℤ) (L : Lists) : ∃ H : Set AxisZ, MeasurableSet H ∧
    ∀ X, RegularAxis X → (X ∈ H ↔ Hit N β ℓ i x L X) := by
  let H := Counting.pairSet N (i-1) β (Lists.read.{0} L) (visitSet N 1 (ℓ/4) (i,x))
  have hH : MeasurableSet H :=
    Counting.pairSet_meas (Lists.read_meas.{0} L) _ _ _ (visitSet_meas _ _ _ _)
  exact ⟨{X | (X,PUnit.unit.{1}) ∈ H},hH.preimage (measurable_id.prodMk measurable_const),
    fun X hX => Counting.pairSet_iff (w := (X,PUnit.unit.{1}))
      (P := fun _ => Visit 1 (ℓ/4) (i,x)) hX fun _ hi => visitSet_iff hX hi⟩

lemma hit_evidence {S : Scales} {I : Finset ℕ} {R N β ℓ v L₁ L₂ L₃ C : ℝ} {i x : ℤ} {L : Lists}
    (hp : Placed S I R N β ℓ i x L) {X Y : AxisZ} (hY : Rel (-(i:ℝ)) x X Y)
    (hL₁ : 0 ≤ L₁) (h1 : L₁+2 ≤ C) (h2 : L₂ ≤ C) (h3 : L₃+2 ≤ C)
    (hm : Hit N β ℓ i x L X) {j : ℕ} (hj : j ∈ I)
    (h : Control Y v (radius j) (S.W (radius j)) (S.B (radius j)) L₁ L₂ L₃ R) :
    Counting.Evidence v N (radius j) (S.B (radius j)) (S.W (radius j)) C
      (centre (radius j) (S.W (radius j)) i x) X L.rewards := by
  obtain ⟨q,hE,hq⟩ := hm
  refine B2.evidence_of (offers := L.offer) h hY (one_le_pow₀ one_le_two)
    (hp.width j hj).2 (hp.slack j hj).2 (hp.room j hj) hp.top hp.long
    hL₁ h1 h2 h3 (hp.slack j hj).1 (hp.width j hj).1 hp.site hE fun k => ?_
  obtain ⟨hk,c,hc,ht,hs⟩ := hq k
  refine ⟨near_top.mp hk,c,hc,ht,?_⟩
  change |((q k).site c:ℝ) - x| ≤ 4 * (ℓ/4) at hs
  rwa [show 4 * (ℓ/4) = ℓ by ring] at hs

end TetrominoDeposition.Sh.Upright.Cuts.B2
