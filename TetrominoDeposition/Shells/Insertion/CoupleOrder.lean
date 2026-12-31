/-
Le Chen. S6 insertion. Conditioning increases every measurable upper test of the probes. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.CoupleRise

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}
  {read : Reader} {b : Band} {r : Request}

lemma local_prob {μ : Measure AxisZ} [IsProbabilityMeasure μ] (he : Extraction read)
    (hb : 0 < b.span) : IsProbabilityMeasure (localLaw μ read b) :=
  (Measure.isProbabilityMeasure_map_iff (extract_meas he hb (0,0)).aemeasurable).mpr inferInstance

lemma local_proper (h : MarkedClocks α P N B) (he : Extraction read) (hb : 0 < b.span) :
    let Q := P.map (Cell.stored N B)
    ∀ᵐ x ∂localLaw (Q.prod Q) read b, Proper b x := by
  have hg : MeasurePreserving (Cell.stored N B) P (P.map (Cell.stored N B)) :=
    ⟨Cell.stored_meas h,rfl⟩
  have hf := (extract_meas he hb (0,0)).comp (hg.prod hg).measurable
  dsimp only [localLaw]
  rw [← (hg.prod hg).map_eq,Measure.map_map (extract_meas he hb (0,0)) (hg.prod hg).measurable]
  refine (ae_map_iff hf.aemeasurable (proper_meas b)).mpr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Selected.good_half_ae h),
    Measure.quasiMeasurePreserving_snd.ae (Selected.good_half_ae h)] with w hx hy
  exact ((he b hb).2 _ _ (hx.axis hy)).1

lemma probes_increase (h : MarkedClocks α P N B) (he : Extraction read)
    (ha : Admissible ((P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))) read r)
    (A : Set (Probe → Bool)) (hm : MeasurableSet A) (hu : IsUpperSet A) :
    let Q := P.map (Cell.stored N B)
    let ν := localLaw (Q.prod Q) read r.band
    (ν.map (bits r.band)).real A ≤
      ((ProbabilityTheory.cond ν r.event).map (bits r.band)).real A := by
  let Q := P.map (Cell.stored N B)
  let ν := localLaw (Q.prod Q) read r.band
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (Cell.stored_meas h).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν := local_prob he ha.1
  have hp : 0 < ν.real r.event :=
    ENNReal.toReal_pos ha.2.2.2.ne' (measure_ne_top ν r.event)
  have hv : Upward r.band (bits r.band ⁻¹' A) :=
    fun _ _ hx hy hxy ha => hu ((bits_le hx hy).mpr hxy) ha
  have hi := reference_pair h he ha.1 ha.2.1 (hm.preimage (bits_meas _)) ha.2.2.1 hv
  dsimp only [Measure.real]
  rw [Measure.map_apply (bits_meas _) hm,Measure.map_apply (bits_meas _) hm,
    cond_apply ha.2.1,ENNReal.toReal_mul,ENNReal.toReal_inv]
  exact (le_inv_mul_iff₀ hp).mpr hi

end TetrominoDeposition.Shells.Insertion
