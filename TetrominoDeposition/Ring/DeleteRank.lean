/-
Le Chen. Deleting one specified launch leaves an independent stream. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.Relative
public import TetrominoDeposition.Ring.Miss

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ring

def skipIndex (j k : ℕ) := if k < j then k else k+1

def eraseRank {E : Type} (j : ℕ) (z : ℕ → E) := fun k => z (skipIndex j k)

lemma skipIndex_injective (j : ℕ) : Injective (skipIndex j) := by
  intro k l h
  unfold skipIndex at h
  split at h <;> split at h <;> omega

variable {E : Type} [MeasurableSpace E] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {ν : Measure E} {Z : Ω → ℕ → E}

lemma IID.eraseRank (h : IID P ν Z) (j : ℕ) : IID P ν (Ring.eraseRank j ∘ Z) :=
  ⟨Measurable.of_eval fun _ => h.1.eval,
    h.2.1.precomp (g := skipIndex j) (skipIndex_injective j),
    fun k => h.2.2 (skipIndex j k)⟩

lemma IID.erased_indep (h : IID P ν Z) (j : ℕ) :
    IndepFun (fun ω => Z ω j) (Ring.eraseRank j ∘ Z) P := by
  have hd : Disjoint ({j} : Set ℕ) (range (skipIndex j)) := by
    refine disjoint_left.mpr ?_
    rintro _ hj ⟨k,rfl⟩
    change skipIndex j k = j at hj
    unfold skipIndex at hj
    split at hj <;> omega
  let f := fun u : ({j} : Set ℕ) → E => u ⟨j,rfl⟩
  let g := fun u : range (skipIndex j) → E => fun k => u ⟨skipIndex j k,k,rfl⟩
  have mf : Measurable f := measurable_pi_apply (⟨j,rfl⟩ : ({j} : Set ℕ))
  have mg : Measurable g := Measurable.of_eval fun k =>
    measurable_pi_apply (⟨skipIndex j k,k,rfl⟩ : range (skipIndex j))
  exact (h.2.1.indepFun_set _ _ hd (fun _ => h.1.eval)).comp mf mg

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma height_insert (z : Stream L) (j i : ℕ) :
    height z (j+1+i) =
      run ((List.range i).map (later (j+1) z)) (launch (height z j) (z j)) := by
  unfold height
  rw [prefix_cut z (Nat.le_add_right (j+1) i),Nat.add_sub_cancel_left,
    run_append,List.range_succ,List.map_append,List.map_singleton,run_snoc]

omit [NeZero L] in
lemma height_erase (z : Stream L) (j i : ℕ) :
    height (eraseRank j z) (j+i) =
      run ((List.range i).map (later (j+1) z)) (height z j) := by
  have he : (List.range j).map (eraseRank j z) = (List.range j).map z := by
    apply List.map_congr_left
    intro k hk
    simp only [eraseRank,skipIndex,ite_eq_left (List.mem_range.mp hk)]
  have ht : later j (eraseRank j z) = later (j+1) z := by
    funext k
    change z (skipIndex j (j+k)) = z (j+1+k)
    rw [skipIndex,ite_eq_right (not_lt.mpr (Nat.le_add_right j k)),add_right_comm j k 1]
  unfold height
  rw [prefix_cut (eraseRank j z) (Nat.le_add_right j i),Nat.add_sub_cancel_left,he,ht,run_append]

end TetrominoDeposition.Ring
