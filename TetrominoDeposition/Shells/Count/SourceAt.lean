/-
Le Chen. Read one change with quiet entrance and a replay on the output. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.SourceRaised
public import TetrominoDeposition.Shells.Count.SourceDensity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

open Common (source single)
open Insertion (Original Reader Request Rule uniforms changed)

lemma source_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ}
    {μ : Measure AxisZ} [IsProbabilityMeasure μ] {read : Reader} {k : Request → Rule}
    {v r B W C ξ K b L h : ℝ} {z : Centre}
    (ho : Original P f μ) (hc : ∀ X, RegularAxis X → Cutting X)
    (hB : 0 < B) (hW : 2 ≤ W) (hC : 10 ≤ C) (hK : 1 ≤ K)
    (hb : b ≤ r/2) (hL : L ≤ K*B) (hh : 2*(100*C)*B ≤ h) (hu : h ≤ L)
    (hd : Common.Change P f μ read k v r B W (100*C) ξ K z.1 z.2 b L h) :
    Nonempty (Draw P f μ v r B W C ξ K z) := by
  obtain ⟨q,G,H,hs,hw,_,hm,_,hf,hG,hi,hp,hH,_,hchance⟩ := hd
  obtain ⟨hl,hcorrect⟩ := hf.2 (source z.1) Finset.univ
    (fun i _ j _ hn => (hn (Subsingleton.elim i j)).elim)
  let out := changed read k (single q) (source z.1) Finset.univ
  have hact : Measurable out :=
    (hf.1.2.2.1 Finset.univ).2.comp (measurable_prodMk_left (x := source z.1))
  refine ⟨⟨G,H,out,hG,hi,hp,hH.1,hact,source_density hK hm hl,hchance,?_⟩⟩
  have : IsProbabilityMeasure (uniforms Unit) := by unfold uniforms; infer_instance
  filter_upwards [hcorrect,Measure.quasiMeasurePreserving_fst.ae (ho.quiet (z.1-2*r))]
    with w hw' hq hpass
  have hr : Raised z b W (f w.1) (out (f w.1,w.2)) := source_raised hc hs hw hw'
  exact ⟨b,L,h,hL,hr,hB,hW,hC,hb,hh,hu,(hH.2 _ hr.new).mp hpass,hq⟩

end TetrominoDeposition.Shells.Count
