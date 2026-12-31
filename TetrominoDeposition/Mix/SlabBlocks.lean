/-
Le Chen. Helper 3 of `Mix/SlabToolsTarget.lean`: tests on disjoint time
intervals. The clocks of disjoint regions are independent.
-/
module

public import TetrominoDeposition.Mix.SlabToolsTarget
public import TetrominoDeposition.Cell.DisjointRegions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Cell (ClockField Tag clocksOf region)
open Cell.SpatialTest Cell.BoxRedraw

/-- Countably many local tests together. -/
lemma local_all {ι : Type*} [Countable ι] {A : Tag → Set Time} {G : ι → Set ClockField}
    (h : ∀ i, IsLocal A (G i)) : IsLocal A (⋂ i, G i) := by
  choose D hD e using h
  exact ⟨⋂ i, D i,MeasurableSet.iInter hD,by rw [preimage_iInter]; exact iInter_congr e⟩

lemma strip_time {Z : Set ℤ} {a a' b b' : Time} (ha : a ≤ a') (hb : b' ≤ b) (p : Tag) :
    strip Z a' b' p ⊆ strip Z a b p :=
  fun _ hv => ⟨hv.1,ha.trans_lt hv.2.1,hv.2.2.trans hb⟩

theorem blockTests.{v} : BlockTests.{v} := by
  intro S _ X Z τ hτ G p M hG hp
  have hφ : Antitone fun j => X.physical (τ j) := fun i j hij => phys_mono X (hτ hij)
  have e : {x : ClockField | ∀ j < M, x ∈ G j} = ⋂ j : {j // j < M}, G j := by
    ext x
    simp
  refine ⟨?_,?_⟩
  · rw [e]
    exact local_all fun j => (hG j j.2).mono fun q => strip_time (hφ (by omega : j.1+1 ≤ M))
      (hφ (Nat.zero_le _)) q
  · choose! E hE he using hG
    have hd : ∀ q : Tag, Pairwise fun i j =>
        Disjoint (strip Z (X.physical (τ (i+1))) (X.physical (τ i)) q)
          (strip Z (X.physical (τ (j+1))) (X.physical (τ j)) q) := by
      have key (q : Tag) (i j : ℕ) (hij : i < j) :
          Disjoint (strip Z (X.physical (τ (i+1))) (X.physical (τ i)) q)
            (strip Z (X.physical (τ (j+1))) (X.physical (τ j)) q) :=
        Set.disjoint_left.2 fun v h1 h2 =>
          absurd (h2.2.2.trans (hφ (by omega : i+1 ≤ j))) (not_le.2 h1.2.1)
      intro q i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact key q i j h
      · exact (key q j i h).symm
    have ind := Cell.regions_independent X.clocks hd
    have k := ind.measure_inter_preimage_eq_mul (Finset.range M) (sets := E)
      fun j hj => hE j (Finset.mem_range.1 hj)
    have e2 : {ω | ∀ j < M, clocksOf X.N X.B ω ∈ G j} = ⋂ j ∈ Finset.range M,
        (region (strip Z (X.physical (τ (j+1))) (X.physical (τ j))) ∘ clocksOf X.N X.B) ⁻¹'
          E j := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range]
      refine forall₂_congr fun j hj => ?_
      rw [he j hj]
      rfl
    rw [e2, k]
    refine (Finset.prod_le_pow_card _ _ p fun j hj => ?_).trans_eq (by rw [Finset.card_range])
    have hj := Finset.mem_range.1 hj
    refine le_trans (le_of_eq ?_) (hp j hj)
    rw [he j hj]
    rfl

end TetrominoDeposition.Mix
