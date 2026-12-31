/-
Le Chen. L:jar-price, T:line-variance. Sum the exact insertion estimates at one box size
(Chapter 13). Success implies the corresponding ordinary record. These records are disjoint on good
clocks, which suffices for measure_iUnion₀.
-/
module

public import TetrominoDeposition.LineVariance.AncestorGain.Rates
public import TetrominoDeposition.LineVariance.AncestorGain.Records
public import TetrominoDeposition.Cell.SumRecords

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.LineVariance.AncestorGain

open Graphical EveryJar SelectedSpacing
open Cell.Competition (multiply_real)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}
  {q m : ℕ} {J : Gap q} {T : Time} {D : ℝ}

lemma Gap.mass_lower (hx : ExtraMass.{u}) (h : Inputs μ P N B)
    (hd : 0 < D) (hp : JarParameters μ) (hT : 2 ≤ T)
    (hm : (m:ℝ) ≤ D * Real.log (2 + (T:ℝ))) (hv : J.valid T m) :
    rate D μ T * P.real {ω | J.ordinary T (N ω) (B ω)} ≤
      P.real {ω | J.success T (N ω) (B ω)} := by
  by_cases hg : 0 < μ.real {J.g}
  · have hk := (Nat.cast_le (α := ℝ)).mpr hv.2.2.2.2.1
    rw [Gap.success_mass hx h hT hv]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    split
    · rename_i hw
      have he := hv.2.2.2.2.2
      rw [ite_eq_left hw] at he
      exact two_lower hp hT hg he.1 (hk.trans hm)
    · exact one_lower hd hp hT hg (hk.trans hm)
  · have he : P.real {ω | J.ordinary T (N ω) (B ω)} = 0 := by
      rw [measureReal_eq_zero_iff]
      apply measure_mono_null _ (ae_iff.mp (supported_marks h))
      intro ω ho hs
      obtain ⟨k,hk⟩ := Gap.mark_seen hv ho
      exact hg (hk ▸ hs k)
    rw [he,mul_zero]
    exact measureReal_nonneg

def covered (N : Ω → Counts) (B : Ω → Marks) (T : Time) (S : Set (Gap q)) : Set Ω :=
  ⋃ J : S, {ω | J.val.ordinary T (N ω) (B ω)}

def inserted (N : Ω → Counts) (B : Ω → Marks) (T : Time) (S : Set (Gap q)) : Set Ω :=
  ⋃ J : S, {ω | J.val.success T (N ω) (B ω)}

lemma inserted_meas (hw : WindowRecords.{u}) (h : Inputs μ P N B)
    (hT : 2 ≤ T) {S : Set (Gap q)} (hv : ∀ J ∈ S, J.valid T m) :
    MeasurableSet (inserted N B T S) :=
  MeasurableSet.iUnion fun J : S => Gap.success_meas hw h hT (hv J J.property)

lemma union_lower (hs : JarSpacing.{u}) (h : Inputs μ P N B)
    (hd : 0 < D) (hp : JarParameters μ) (hT : 2 ≤ T)
    (hm : (m:ℝ) ≤ D * Real.log (2 + (T:ℝ))) {S : Set (Gap q)}
    (hv : ∀ J ∈ S, J.valid T m)
    (hu : ∀ᵐ ω ∂P, ∀ J ∈ S, ∀ K ∈ S,
      J.ordinary T (N ω) (B ω) → K.ordinary T (N ω) (B ω) → J = K) :
    rate D μ T * P.real (covered N B T S) ≤ P.real (inserted N B T S) := by
  let F := fun J : S => {ω | J.val.ordinary T (N ω) (B ω)}
  let E := fun J : S => {ω | J.val.success T (N ω) (B ω)}
  have disj : Pairwise (fun J K => AEDisjoint P (E J) (E K)) := by
    intro J K hne
    apply measure_mono_null _ (ae_iff.mp hu)
    rintro ω ⟨hJ,hK⟩ uniq
    exact hne (Subtype.ext (uniq J J.property K K.property
      (Gap.success_ordinary (hv _ J.property) hJ)
      (Gap.success_ordinary (hv _ K.property) hK)))
  have meas (J : S) : NullMeasurableSet (E J) P :=
    (Gap.success_meas hs.2.1 h hT (hv _ J.property)).nullMeasurableSet
  have hc := rate_nonneg hd hp hT
  change rate D μ T * P.real (⋃ J, F J) ≤ P.real (⋃ J, E J)
  rw [multiply_real hc, measure_iUnion₀ disj meas]
  refine (mul_le_mul_of_nonneg_left (measure_iUnion_le (μ := P) F) zero_le).trans ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun J => (multiply_real hc).mp
    (Gap.mass_lower hs.2.2 h hd hp hT hm (hv _ J.property))

end TetrominoDeposition.LineVariance.AncestorGain
