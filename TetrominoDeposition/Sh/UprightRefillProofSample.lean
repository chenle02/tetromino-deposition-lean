/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. A common conditional event for all ordinary clocks
at one integer origin. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofFrequency
public import TetrominoDeposition.Sh.UprightRefillProofGiven
public import TetrominoDeposition.Sh.UprightRefillProofRefilling

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Films

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ n e K : ℝ} {N : Ω → Counts}
open Cell (Copies)
open Cell.Chord (Film frames flags)
open Shells.Variables (Readers)
variable {μ : Measure Film} [IsProbabilityMeasure μ]
  {G : ℝ → Set Copies} {U : Variables.Readers} {θ Z A : ℝ}

def Accepted (U : Variables.Readers) (G : ℝ → Set Copies) (θ Z : ℝ) (j : ℕ) (x : Copies) :=
  x ∈ G 1 ∧ x ∈ Variables.good U θ Z 1 j

def Success (U : Variables.Readers) (G : ℝ → Set Copies) (θ Z : ℝ) (Q : ℕ → Box)
    (s : ℝ) (k : ℤ) (j : ℕ) (m f : Counts) : Prop :=
  good m ∧ good f ∧ ∃ x : Copies, Sees s k m x.1 ∧ Sees s k f x.2 ∧
    Patch (Q j) s k x.1 x.2 ∧ Accepted U G θ Z j x ∧ Accepted U G θ Z j (exchange (Q j) s k x)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 600000 in
lemma sample (hm : MarkedClocks 1 μ frames flags) (hc : Clocks P N)
    (hg : ∀ᵐ w ∂(μ.prod μ).prod (μ.prod μ), axes w ∈ G 1)
    (hf : BandLaw.Frequent μ U θ Z A) (Q : ℕ → Box) (s : ℝ) (k : ℤ) (he : 0 < e)
    (hI : (scales ρ n).Nonempty) (ht : Real.exp ((1-A*(e/40))*(scales ρ n).card) ≤ K) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ (1+40/e)*K ∧
      ∀ x ∈ E, good (N x) ∧ Most ρ n e fun j =>
        Usually P (fun y => Success U G θ Z Q s k j (N x) (N y)) := by
  obtain ⟨f,hl,hs⟩ := realize hc hm s k
  let h := hl.prod hl
  let r := axes ∘ Prod.map f f
  have hr : MeasurePreserving r ((P.prod P).prod (P.prod P)) ((law μ).prod (law μ)) :=
    (four_law hm).comp h
  let V := BandLaw.both U Q s k
  let F := fun j => r ⁻¹' (Variables.good V θ Z 1 j)ᶜ
  obtain ⟨hv,hb⟩ := hf Q s k
  obtain ⟨hE,hb'⟩ := hb (1-ρ/2) (1-ρ/4) n (e/40)
  refine given (fail := F) hc he hI (fun j _ => hr.measurable (hv j).compl) ?_ ?_
  · let E := Variables.excess V θ Z 1 (1-ρ/2) (1-ρ/4) n (e/40)
    have heq : {x | e/40 * ((scales ρ n).card:ℝ) <
        (((scales ρ n).filter fun j => x ∈ F j).card:ℝ)} = r ⁻¹' E := by
      ext x
      simp only [E,Variables.excess,mem_ofPred_eq,mem_preimage]
      have he' : ((scales ρ n).filter fun j => x ∈ F j) =
          ((scales ρ n).filter fun j => r x ∉ Variables.good V θ Z 1 j) :=
        Finset.filter_congr fun _ _ => Iff.rfl
      rw [he']
      rfl
    rw [heq,hr.measureReal_preimage hE.nullMeasurableSet]
    exact hb'.trans ht
  · have ha := ae_all_iff.mpr fun j => patch_ae hm (Q j) s k
    have ha' := ae_all_iff.mpr fun j => swap_ae hm (Q j) s k hg
    filter_upwards [h.quasiMeasurePreserving.ae hg,h.quasiMeasurePreserving.ae ha,
      h.quasiMeasurePreserving.ae ha',Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae hs] with w hw hp hswap h1 h2 j _ hj
    have hv' : r w ∈ Variables.good V θ Z 1 j := by by_contra hbad;exact hj hbad
    obtain ⟨ho,hf'⟩ := (BandLaw.good_both j).mp hv'
    exact ⟨h1.1,h2.1,r w,h1.2,h2.2,hp j,⟨hw,ho⟩,hswap j,hf'⟩

end TetrominoDeposition.Sh.Upright.Refill.Films
