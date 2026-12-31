/-
Le Chen. S6 insertion. Open interiors select exactly their own newly inserted launches. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ActualPoints

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {I : Type} {μ : Measure AxisZ} {read : Reader} {k : Request → Rule}
  {r : I → Request} {o : I → Origin} {J : Finset I}
variable {X Y : AxisZ} {d : I → Code}

lemma read_union (p : Plan μ read k r) (hc : Compatible r o J)
    (hx : RegularAxis X) (hy : RegularAxis Y) (hd : ∀ i, Proper (r i).band (d i))
    (he : ∀ t z, Launch Y t z ↔ Launch X t z ∨ ∃ i ∈ J, Added (o i) (d i) t z)
    {i : I} (hi : i ∈ J) (t : ℝ) (z : Tag) :
    Holds (read (r i).band (o i) Y) t z ↔
      Holds (read (r i).band (o i) X) t z ∨ Holds (d i) t z := by
  have hb := (p.adm i).1
  have hg (u : ℝ) (w : Tag) :
      Added (o i) (read (r i).band (o i) Y) u w ↔
        Added (o i) (read (r i).band (o i) X) u w ∨ Added (o i) (d i) u w := by
    rw [Split.added_read p.extract hb hy,Split.added_read p.extract hb hx,he]
    constructor
    · rintro ⟨ht,h|⟨j,hj,h⟩⟩
      · exact .inl ⟨ht,h⟩
      have hij : i = j := by
        by_contra hn
        exact hc i hi j hj hn u w.1 ht (added_inside (hd j) h)
      subst j
      exact .inr h
    · rintro (⟨ht,h⟩|h)
      · exact ⟨ht,.inl h⟩
      · exact ⟨added_inside (hd i) h,.inr ⟨i,hi,h⟩⟩
  simpa only [Added,add_sub_cancel_right] using hg (t+(o i).1) (z.1+(o i).2,z.2)

lemma actual_correct (p : Plan μ read k r) (hc : Compatible r o J)
    (hx : RegularAxis X) (hq : Quiet r o X) (ha : Clear r o d)
    (hf : ∀ i, Fresh (r i).band (read (r i).band (o i) X) (d i))
    (hs : SimpleCounts (update o J X d)) (hj : update o J X d ∈ jointEvent read r o J) :
    Correct read r o J X d := by
  have hd := fun i => (hf i).1
  have hu := actual_disjoint hx hd hs ha
  obtain ⟨hy,he⟩ := plant_collection hx hd hu
  refine ⟨hx,hy,hq,quiet_result hq ha he,hf,hu,he,fun i hi => ?_⟩
  have hre := (p.extract _ (p.adm i).1).2 (o i)
  exact ⟨mem_iInter.mp (mem_iInter.mp hj i) hi,merged_of_points
    (hre _ hx).1 (hf i) (hre _ hy).1 (read_union p hc hx hy hd he hi)⟩

end TetrominoDeposition.Shells.Insertion
