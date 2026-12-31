/-
Le Chen. L:jar-price, T:line-variance. Ordinary and successful finite records, Chapter 13.
Use the countable word reader as in Cell/WindowReader and the tuple encoding of
Cell/TurnRecord.
-/
module

public import TetrominoDeposition.LineVariance.AncestorGain.PriceTarget
public import TetrominoDeposition.Cell.EqualSlices

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.LineVariance.AncestorGain

open Graphical EveryJar SelectedSpacing
open Cell.Competition (sliceEnd slice_bounds sliceWidth)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}
  {q m : ℕ} {J : Gap q} {T : Time} {n : Counts} {b : Marks}

instance (q : ℕ) : Countable (Gap q) :=
  Function.Injective.countable (f := fun J : Gap q =>
    (J.slice,J.mask,J.U,J.W,J.V,J.A,J.D,J.g,J.wait)) (by
      rintro ⟨_,_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_,_⟩
      simp)

lemma Gap.success_ordinary (hv : J.valid T m) (hs : J.success T n b) :
    J.ordinary T n b := by
  have ha : (J.A ++ J.D).filter (fun z => z.1 != -1) = J.A ++ J.D := by
    refine List.filter_eq_self.mpr fun z hz => ?_
    simpa using (hv.2.2.1 z hz).2
  rw [List.filter_append] at ha
  unfold Gap.success Gap.read at hs
  unfold Gap.ordinary Gap.read
  exact ⟨hs.1, by
    have he := hs.2
    split at he
    · obtain ⟨e,he⟩ := he
      rw [he]
      simpa using ha
    · rw [he]
      simpa using ha⟩

/-- An ordinary record contains the prescribed mark, on the adjacent
letter specified by the departure or wait rule. -/
lemma Gap.mark_seen (hv : J.valid T m) (ho : J.ordinary T n b) :
    ∃ k, b k = J.g := by
  have hz : ∃ a, (a,J.g) ∈ J.A ++ J.D := by
    have hadj := hv.2.2.2.2.2
    split at hadj
    · obtain ⟨_,a,L,he⟩ := hadj
      exact ⟨a,by simp [he]⟩
    · obtain ⟨a,L,he⟩ := hadj
      exact ⟨a,by simp [he]⟩
  obtain ⟨a,ha⟩ := hz
  rw [← ho.2] at ha
  have hmem := (List.mem_filter.mp (List.mem_filter.mp ha).1).1
  obtain ⟨j,_,he⟩ := List.mem_map.mp (List.mem_reverse.mp hmem)
  exact ⟨_, congrArg Prod.snd he⟩

omit [IsProbabilityMeasure P] in
lemma supported_marks (h : Inputs μ P N B) :
    ∀ᵐ ω ∂P, ∀ k, 0 < μ.real {B ω k} := by
  refine ae_all_iff.mpr fun k => ?_
  refine ((h.2.2.2.2 k).ae_iff (p := fun g => 0 < μ.real {g})
    (measurable_of_countable _)).mpr (ae_iff_of_countable.mpr ?_)
  intro g hg
  exact ENNReal.toReal_pos hg (measure_ne_top _ _)

lemma Gap.success_meas (hw : WindowRecords.{u}) (h : Inputs μ P N B) (hT : 2 ≤ T)
    (hv : J.valid T m) : MeasurableSet {ω | J.success T (N ω) (B ω)} := by
  let L := 2*q+2
  let _ : MeasurableSpace (List (Ring.Letter L)) := ⊤
  let _ : MeasurableSingletonClass (List (Ring.Letter L)) := ⟨fun _ => trivial⟩
  obtain ⟨hst,htT,_⟩ := slice_bounds hT hv.1
  let s := sliceEnd T J.slice
  let t := sliceEnd T (J.slice+1)
  have mu := (hw (-q:ℤ) L t T T htT le_rfl).2 μ Ω P N B h
  have mx := (hw (-q:ℤ) L s t T hst htT).2 μ Ω P N B h
  have mw := (hw (-q:ℤ) L 0 s T bot_le (hst.trans htT)).2 μ Ω P N B h
  let F : Set (List (Ring.Letter L) × List (Ring.Letter L) × List (Ring.Letter L)) :=
    {r | (r.1 = J.U ∧ r.2.2 = J.W ∧ (r.2.1.filter fun z => !(J.mask z.1)) = J.V) ∧
      let X := r.2.1.filter fun z => J.mask z.1
      if J.wait then ∃ e : Mark, X = J.A ++ (-1,e) :: (-1,J.g) :: J.D
      else X = J.A ++ (-1,J.g) :: J.D}
  exact (mu.prodMk (mx.prodMk mw)) (Set.to_countable F).measurableSet

lemma Gap.success_mass (hx : ExtraMass.{u}) (h : Inputs μ P N B) (hT : 2 ≤ T)
    (hv : J.valid T m) :
    P.real {ω | J.success T (N ω) (B ω)} =
      (if J.wait then twoFactor μ (sliceWidth T) (J.A.length + J.D.length) J.g
       else oneFactor μ (sliceWidth T) (J.A.length + J.D.length) J.g) *
      P.real {ω | J.ordinary T (N ω) (B ω)} := by
  obtain ⟨hst,htT,he⟩ := slice_bounds hT hv.1
  have hm := hx (-q:ℤ) (2*q+2) _ _ _ hst htT μ Ω P N B h J.mask (-1) hv.2.1
    J.U J.W J.A J.D J.V J.g hv.2.2.1 hv.2.2.2.1
  rw [he] at hm
  cases hj : J.wait
  · simpa only [Gap.success,Gap.ordinary,Gap.read,hj,Bool.false_eq_true,↓reduceIte] using hm.1
  · simpa only [Gap.success,Gap.ordinary,Gap.read,hj,↓reduceIte] using hm.2

end TetrominoDeposition.LineVariance.AncestorGain
