/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Remove an auxiliary independent copy by projection
before shifting. Then remove the unused half of the original axis by the measurable section
argument. Both operations preserve the fixed-cut bound. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofShift
public import TetrominoDeposition.Sh.UprightPositiveCutsProofFiber

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First.Films

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
open Cell (AxisZ Copies RecordZ Catalogue)
open Cell.Chord (Film frames flags tape filmSpace emptyFilm tape_meas)
open Exchange (half axes readTape readTape_meas)
open Shells.Variables (Readers sampled)
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {μ : Measure Film} [IsProbabilityMeasure μ]

lemma project_good {B : Set Copies} {G : Set Copies} {K : ℝ}
    (hm : MarkedClocks 1 μ frames flags) (hb : MeasurableSet B)
    (hK : ((law μ).prod (law μ)).real B ≤ K)
    (hg : ∀ᵐ w ∂(μ.prod μ).prod (μ.prod μ), axes w ∈ G) :
    ∃ A : Set Pair, MeasurableSet A ∧ (μ.prod μ).real Aᶜ ≤ K ∧
      ∀ p ∈ A, ∃ y, (read p,y) ∈ G ∧ (read p,y) ∉ B := by
  have hs := Measure.measurePreserving_swap (μ := μ.prod μ) (ν := μ.prod μ)
  have hf := (four_law hm).comp hs
  apply project_ae (E := ((axes ∘ Prod.swap) ⁻¹' B)ᶜ)
  · rw [compl_compl,measureReal_def,hf.measure_preimage hb.nullMeasurableSet]
    exact hK
  · filter_upwards [hs.quasiMeasurePreserving.ae hg] with w hw
    exact fun h => ⟨read w.1,hw,h⟩

lemma sample {B : Set Copies} {G : Set Copies} {K ρ : ℝ}
    (hm : MarkedClocks 1 μ frames flags) (hc : Clocks P N) (d : Data)
    (hb : MeasurableSet B) (hK : ((law μ).prod (law μ)).real B ≤ K*d.n^(-20:ℝ))
    (hg : ∀ᵐ w ∂(μ.prod μ).prod (μ.prod μ), axes w ∈ G) :
    ∃ F, Rare ρ K d P F ∧
      ∀ o ∈ bulk d.n d.H ρ, ∀ ω, (o,ω) ∉ F → (d.atCut (N ω) o).Quiet →
        ∃ z ∈ G, z ∉ B ∧ Reads (system d (N ω) o) z.1 := by
  obtain ⟨A,hA,hcost,hpair⟩ := project_good hm hb hK hg
  obtain ⟨f,hf,hmp,hread⟩ := shifted_reader hm hc d
  obtain ⟨H,hsub,hH,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hread)
  let E := (f ⁻¹' Aᶜ) ∪ (univ ×ˢ H)
  have he : MeasurableSet E := (hf hA.compl).union (MeasurableSet.univ.prod hH)
  have hp (o : Cut) : (P.prod P).real {x | (o,x) ∈ E} ≤ K*d.n^(-20:ℝ) := by
    rw [show {x | (o,x) ∈ E} = ((fun w => f (o,w)) ⁻¹' Aᶜ ∪ H) by
      ext w
      simp [E]]
    apply (measureReal_union_le _ _).trans
    rw [measureReal_def,measureReal_def,(hmp o).measure_preimage hA.compl.nullMeasurableSet,
      hzero,ENNReal.toReal_zero,add_zero]
    exact hcost
  obtain ⟨F,hF,hout⟩ := exceptional (ρ := ρ) (d := d) he (fun o _ => hp o)
  refine ⟨F,hF,?_⟩
  intro o ho ω hω hq
  obtain ⟨x,hx⟩ := hout o ho ω hω
  have ha : f (o,x,ω) ∈ A := by
    by_contra hn
    exact hx (.inl hn)
  obtain ⟨y,hy,hy'⟩ := hpair _ ha
  refine ⟨(read (f (o,x,ω)),y),hy,hy',?_⟩
  by_contra hn
  exact hx (.inr ⟨mem_univ _,hsub (fun h => hn (h o hq))⟩)

end TetrominoDeposition.Sh.Upright.Refill.First.Films
