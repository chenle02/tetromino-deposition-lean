/-
Le Chen. Reading and averaging the first pair of reversed starts. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Reversal
public import TetrominoDeposition.Ages.RealPartition
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {z T : ℝ}

/-- Assign each outcome to the first witness in a countable cover.
Each piece remains readable from the same clock record. -/
lemma reads_integral_cover {ι : Type*} [Countable ι] [Nonempty ι]
    {V : Ω → Cell.ClockField} {Y : Ω → ℝ} {E : Set Ω} {R : ι → Set Ω} {A : ℝ}
    (hv : Measurable V) (hy : Integrable Y X.law) (he : X.Reads V E)
    (hr : ∀ i, X.Reads V (R i)) (hs : ∀ ω ∈ E, ∃ i, ω ∈ R i)
    (hm : ∀ i, ∀ F : Set Ω, X.Reads V F → F ⊆ E → F ⊆ R i →
      (∫ ω in F, Y ω ∂X.law) ≤ A*X.law.real F) :
    (∫ ω in E, Y ω ∂X.law) ≤ A*X.law.real E := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ι
  let S := fun n => E ∩ R (f n)
  have ht : ∀ n, X.Reads V (disjointed S n) :=
    reads_disjointed (D := S) fun n => he.inter (hr (f n))
  have hu : E = ⋃ n, disjointed S n := by
    rw [iUnion_disjointed]
    ext ω
    rw [mem_iUnion]
    refine ⟨fun hω => ?_,fun ⟨_,h'⟩ => h'.1⟩
    obtain ⟨i,hi⟩ := hs ω hω
    obtain ⟨n,rfl⟩ := hf i
    exact ⟨n,hω,hi⟩
  have hn := fun n => (ht n).nullSet hv
  have hd := disjoint_disjointed S
  have hi := hasSum_integral_iUnion_ae hn (hd.mono fun _ _ h => h.aedisjoint) hy.integrableOn
  rw [hu]
  refine hasSum_le ?_ hi ((real_partition hd hn).mul_left A)
  intro n
  have hsub := disjointed_subset S n
  exact hm (f n) _ (ht n) (hsub.trans inter_subset_left) (hsub.trans inter_subset_right)

lemma reversal_read (h : LineInput.{v}) (hk : X.KernelInput) (hz : 0 ≤ z) (hT : 0 ≤ T)
    (u B : ℝ) (N : ℕ) : X.Reads (X.future z) (X.reversal z T u B N) := by
  have hr (i j : ℤ) : X.Reads (X.future z) (X.success z T u B i j) :=
    (X.future_sees h hk hz le_rfl T).test hk hz hT u i j _
  unfold reversal
  refine reads_exists fun i => reads_exists fun j => ?_
  exact (((hr i 0).inter (hr j N)).restrict (j ≤ i)).congr
    (Eventually.of_forall fun _ => and_comm)

lemma reversal_integral (h : LineInput.{v}) (hk : X.KernelInput) (hz : 0 ≤ z) (hT : 0 ≤ T)
    {Y : Ω → ℝ} {E : Set Ω} {u B A : ℝ} {N : ℕ}
    (hy : Integrable Y X.law) (he : X.Reads (X.future z) E)
    (hs : E ⊆ X.reversal z T u B N)
    (hm : ∀ i j : ℤ, j ≤ i → ∀ F : Set Ω, X.Reads (X.future z) F → F ⊆ E →
      F ⊆ X.success z T u B i 0 → F ⊆ X.success z T u B j N →
      (∫ ω in F, Y ω ∂X.law) ≤ A*X.law.real F) :
    (∫ ω in E, Y ω ∂X.law) ≤ A*X.law.real E := by
  let I := {p : ℤ × ℤ // p.2 ≤ p.1}
  let : Nonempty I := ⟨⟨(0,0),le_rfl⟩⟩
  let R := fun p : I => X.success z T u B p.val.1 0 ∩ X.success z T u B p.val.2 N
  have hr (i j : ℤ) : X.Reads (X.future z) (X.success z T u B i j) :=
    (X.future_sees h hk hz le_rfl T).test hk hz hT u i j _
  refine reads_integral_cover (R := R) (X.clock_cut h z).2.1 hy he
    (fun p => (hr p.val.1 0).inter (hr p.val.2 N)) ?_ ?_
  · intro ω hω
    obtain ⟨i,j,hij,hi,hj⟩ := hs hω
    exact ⟨⟨(i,j),hij⟩,hi,hj⟩
  intro p F hF hE hR
  exact hm _ _ p.property F hF hE (hR.trans inter_subset_left) (hR.trans inter_subset_right)

end TetrominoDeposition.Ages.Diagram
