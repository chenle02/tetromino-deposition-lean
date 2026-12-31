/-
Le Chen. Partition of a finite grid event by the first crossing. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockEvent

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Ages.Diagram

open Cell

variable {Ω : Type*} {G : Finset ℝ}

def firstOn (A : G → Set Ω) (p : G) : Set Ω :=
  {ω | ω ∈ A p ∧ ∀ q : G, q < p → ω ∉ A q}

lemma firstOn_cover (A : G → Set Ω) : (⋃ p, firstOn A p) = ⋃ p, A p := by
  classical
  ext ω
  simp only [mem_iUnion]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,hp.1⟩
  · rintro ⟨p,hp⟩
    let S := Finset.univ.filter fun q : G => ω ∈ A q
    have hs : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
    refine ⟨S.min' hs,(Finset.mem_filter.mp (S.min'_mem hs)).2,?_⟩
    intro q hq hω
    exact hq.not_ge (S.min'_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hω⟩))

lemma firstOn_disjoint (A : G → Set Ω) : Pairwise (Disjoint on firstOn A) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  intro ω hp hq
  rcases lt_or_gt_of_ne hpq with h|h
  · exact hq.2 p h hp.1
  · exact hp.2 q h hq.1

variable [MeasurableSpace Ω] {A : G → Set Ω}

lemma firstOn_reads {X : Diagram Ω} {Y : Ω → ClockField}
    (p : G) (h : ∀ q ≤ p, X.Reads Y (A q)) : X.Reads Y (firstOn A p) := by
  have he : firstOn A p = A p ∩ (⋃ q : {q : G // q < p}, A q.val)ᶜ := by
    ext ω
    simp [firstOn]
  rw [he]
  exact (h p le_rfl).inter (reads_iUnion (S := fun q : {q : G // q < p} => A q.val)
    fun q => h q.val q.property.le).compl

lemma firstOn_sum (P : Measure Ω) [IsFiniteMeasure P]
    (h : ∀ p, NullMeasurableSet (firstOn A p) P) :
    ∑ p, P.real (firstOn A p) = P.real (⋃ p, A p) := by
  rw [← firstOn_cover A]
  simp only [measureReal_def, measure_iUnion₀ ((firstOn_disjoint A).mono
    fun _ _ hd => hd.aedisjoint) h, tsum_fintype, ENNReal.toReal_sum (fun _ _ => measure_ne_top P _)]

end TetrominoDeposition.Ages.Diagram
