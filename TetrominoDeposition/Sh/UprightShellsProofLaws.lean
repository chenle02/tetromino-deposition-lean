/-
Le Chen. T:sh-order, I10g. P:sh-bar-count IV.2. Book, Chapter 20. One support for all
lists of exchanges.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

open Graphical (Counts Clocks)
open Cell (AxisZ Copies stored)
open Sh (full)

universe u

variable {S : Scales} {F : Shape} {ε C v ρ d e : ℝ} {m : ℕ} {E : Tests}

lemma Suite.readings (h : Suite.{u} S v F ε C m E)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) :
    Readings (half P N) C E :=
  ⟨h.1, fun I n k => (h.2.2 I n k).1, fun I n k => ((h.2.2 I n k).2 Ω P N hn).1⟩

/-- Intersect over the assignment list, the copy, the band and the
two discrete test indices. The width is fixed for this assertion. -/
theorem Suite.laws (h : Suite.{u} S v F ε C m E) (hρ : 0 < ρ) (hd : 0 < d) (hde : d < e) :
    Sh.Upright.Swaps.Laws.{u} S.B (reader S.B E) (certified S v F ε C m E) ρ d e := by
  intro Ω _ P _ N hn f Q μ M
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  have hQ : IsProbabilityMeasure Q := Cell.stored_prob hm
  obtain ⟨loc,tail,rare,freq⟩ := reader_probability hm (h.readings hn) S.B hρ hd hde
  refine ⟨fun D _ L => Cell.assignment_law hm (L.map (cylinder S.B D)),
    loc,tail,rare,freq,?_⟩
  intro D _
  let R := (P.prod P).prod (P.prod P)
  have hs := sound_ae hm S.B D
  have hp := (sample_law hm).quasiMeasurePreserving.ae (pass_ae hm (h.readings hn) S.B D)
  have all : ∀ᵐ w ∂R, ∀ L i I n k, let Y := side i (assign S.B D L (sampled f w))
                                 readHalf I Y ∈ E I n k →
                                   Slab S v F ε C m I (precision n k) Y := by
    refine ae_all_iff.mpr fun L => ae_all_iff.mpr fun i => ae_all_iff.mpr fun I =>
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => ?_
    let Y := fun w => side i (assign S.B D L (sampled f w))
    have hy : MeasurePreserving Y R μ := (side_law μ i).comp
      ((Cell.assignment_law hm (L.map (cylinder S.B D))).comp (sample_law hm))
    exact ((h.2.2 I n k).2 Ω P N hn).2 _ R Y hy
      (hs.mono fun _ hw => ⟨(hw L i).1,(hw L i).2 I⟩)
  filter_upwards [hs,hp,all] with w hw ht hu
  exact ⟨hw,ht,hu⟩

end TetrominoDeposition.Shells.Variables.BarSwap
