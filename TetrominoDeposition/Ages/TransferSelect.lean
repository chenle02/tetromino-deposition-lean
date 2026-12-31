/-
Le Chen. A fresh success after the first qualifying site in a finite set. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RealPartition
public import TetrominoDeposition.Ages.ReadScore

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Function

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

/-- Enumerate the sites deterministically and use only the past to
choose one. The event A may depend on the entire diagram. -/
lemma transfer_select (h : LineInput.{v}) (p : ℝ) (F : Finset ℤ)
    {R S : ℤ → Set Ω} {A : Set Ω} {δ : ℝ}
    (hr : ∀ x, X.Reads (X.past p) (R x)) (hs : ∀ x, X.Reads (X.future p) (S x))
    (hp : ∀ x ∈ F, δ ≤ X.law.real (S x))
    (hd : ∀ᵐ ω ∂X.law, ∀ x, ω ∈ R x → ω ∈ S x → ω ∈ A) :
    X.law.real {ω | ∃ x ∈ F, ω ∈ R x} * δ ≤ X.law.real A := by
  by_cases hn : F.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp [measureReal_nonneg]
  obtain ⟨x,hx⟩ := hn
  let : Nonempty F := ⟨⟨x,hx⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat F
  let G := fun n => R (f n)
  let T := disjointed G
  let U := fun n => T n ∩ S (f n)
  have ht (n : ℕ) : X.Reads (X.past p) (T n) :=
    reads_disjointed (fun j => hr (f j)) n
  have he : {ω | ∃ x ∈ F, ω ∈ R x} = ⋃ n, T n := by
    unfold T
    rw [iUnion_disjointed]
    ext ω
    rw [mem_iUnion]
    constructor
    · rintro ⟨y,hy,hω⟩
      obtain ⟨n,hen⟩ := hf ⟨y,hy⟩
      exact ⟨n,by simpa only [G,hen] using hω⟩
    · rintro ⟨n,hn⟩
      exact ⟨_,(f n).property,hn⟩
  obtain ⟨hy,hz,hi⟩ := X.clock_cut h p
  have hT := real_partition (disjoint_disjointed G) (fun n => (ht n).nullSet hy)
  have hu : Pairwise (Disjoint on U) :=
    fun _ _ hij => (disjoint_disjointed G hij).mono inter_subset_left inter_subset_left
  have hU := real_partition hu (fun n =>
    ((ht n).nullSet hy).inter ((hs (f n)).nullSet hz))
  rw [he]
  refine le_trans (hasSum_le ?_ (hT.mul_right δ) hU) ?_
  · intro n
    change X.law.real (T n) * δ ≤ X.law.real (T n ∩ S (f n))
    rw [(ht n).indep (hs (f n)) hi]
    exact mul_le_mul_of_nonneg_left (hp _ (f n).property) measureReal_nonneg
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hd] with ω hω hmem
  obtain ⟨n,hn⟩ := mem_iUnion.mp hmem
  exact hω _ (disjointed_subset G n hn.1) hn.2

end TetrominoDeposition.Ages.Diagram
