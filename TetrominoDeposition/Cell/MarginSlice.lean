/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.MarginRecord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {r m i : ℕ} {y j : ℤ} {u b : ℝ}

omit [MeasurableSpace Ω] in
lemma margin_cover (hy : 1 ≤ y) (u b δ : ℝ) (m : ℕ) (U X W : Ω → List Launch) :
    {ω | margin y u b δ (U ω ++ X ω ++ W ω) ∧ shortTurn y u m (U ω) (X ω) (W ω)} =
      ⋃ J : MarginTag y u b δ m, {ω | J.val.chosen (U ω) (X ω) (W ω)} := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨hr,ht⟩
    obtain ⟨J,g,hu,hw,h⟩ := tag_cover hy hr.1 ht
    rw [hu,hw] at hr
    exact ⟨⟨J,g,(h.margin_iff y u b δ).mp hr⟩,hu,hw,h⟩
  · rintro ⟨J,hu,hw,h⟩
    change margin y u b δ _ ∧ shortTurn y u m _ _ _
    rw [hu,hw]
    exact ⟨(h.margin_iff y u b δ).mpr J.property.2,(h.event hy J.property.1).2⟩

lemma margin_gain (h : MarkedClocks α P N B) (hst : s ≤ t) (htT : t ≤ T)
    (d : ℤ) (L : ℕ) [NeZero L] (hy : 1 ≤ y) (u b δ : ℝ) (m : ℕ) :
    let R := fun a b ω => (windowWord d L (N ω) (B ω) a b).map (decode d)
    let X := fun ω => R t T ω ++ R s t ω ++ R 0 s ω
    let E := {ω | margin y u b δ (X ω) ∧ shortTurn y u m (R t T ω) (R s t ω) (R 0 s ω)}
    let G := {ω | netGain y u b δ (X ω)}
    pairFactor α (t-s) m * P.real E ≤ P.real (E ∩ G) := by
  intro R X E G
  have hm : MeasurableSet G :=
    read_three h d L hst htT (fun U V W => netGain y u b δ (U ++ V ++ W))
  have e : E = ⋃ J : MarginTag y u b δ m,
      {ω | J.val.chosen (R t T ω) (R s t ω) (R 0 s ω)} :=
    margin_cover hy u b δ m _ _ _
  rw [e]
  have hf (J : MarginTag y u b δ m) := read_three h d L hst htT J.val.chosen
  refine compare_union _ _ hf hm ?_ (pair_nonneg _ _ _) ?_
  · intro J K ne
    apply Set.disjoint_left.mpr
    rintro ω ⟨hu,hw,hj⟩ ⟨hu',hw',hk⟩
    exact ne (Subtype.ext (hj.unique hk hy J.property.1 K.property.1
      (hu.symm.trans hu') (hw.symm.trans hw')))
  · intro J
    exact (record_mass h d L hst htT J.property.1.1).trans
      (measureReal_mono fun _ g => GapTag.success.profit g hy J.property.1 J.property.2)

end Competition

end TetrominoDeposition.Cell
