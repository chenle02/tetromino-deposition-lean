/-
Le Chen. S6 insertion. Choose the local rules before specifying any translates. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.CoupleOrder
public import TetrominoDeposition.Shells.Insertion.CoupleRule
public import TetrominoDeposition.Shells.Insertion.CubeProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}
  {read : Reader} {b : Band} {r : Request}

lemma realize_event (h : MarkedClocks α P N B) (he : Extraction read)
    (ha : Admissible ((P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))) read r) :
    let Q := P.map (Cell.stored N B)
    ∃ k, Realizes (localLaw (Q.prod Q) read r.band) r k := by
  let Q := P.map (Cell.stored N B)
  let ν := localLaw (Q.prod Q) read r.band
  let ρ := ProbabilityTheory.cond ν r.event
  have : IsProbabilityMeasure ν := local_prob he ha.1
  have : IsProbabilityMeasure ρ := cond_isProbabilityMeasure (μ := ν) (s := r.event)
    ha.2.2.2.ne'
  have hp : ∀ᵐ x ∂ν, Proper r.band x := local_proper h he ha.1
  have hq : ∀ᵐ x ∂ρ, Proper r.band x := (show ρ ≪ ν from cond_absolutelyContinuous).ae_le hp
  obtain ⟨π,hπ,h₁,h₂,ho⟩ := cube_coupling (ν.map (bits r.band)) (ρ.map (bits r.band))
    (probes_increase h he ha)
  obtain ⟨η,hη,hx,hy,he'⟩ := lift_coupling hp hq π h₁ h₂ ho
  exact rule_of_ordered_pair hx hy he'

lemma realize_all (h : MarkedClocks α P N B) (he : Extraction read) :
    let Q := P.map (Cell.stored N B)
    let μ := Q.prod Q
    ∃ k : Request → Rule, ∀ r, Admissible μ read r →
      Realizes (localLaw μ read r.band) r (k r) := by
  classical
  let Q := P.map (Cell.stored N B)
  let μ := Q.prod Q
  refine ⟨fun r => if ha : Admissible μ read r then (realize_event h he ha).choose
    else ⟨0,fun _ _ => emptyCode⟩,fun r ha => ?_⟩
  change Admissible μ read r at ha
  dsimp only
  rw [dite_eq_left ha]
  exact (realize_event h he ha).choose_spec

end TetrominoDeposition.Shells.Insertion
