/-
Le Chen. Fresh prefix bounds at a suffix-selected site. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ReadScore
public import TetrominoDeposition.Ages.RealPartition

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {A D : Set Ω} {R L : ℤ → Set Ω} {t ε : ℝ}

/-- Order the possible sites once and select the first legal one.
The event D need not be read by either side of the cut alone. -/
lemma picked_prefix (h : LineInput.{v}) (ha : X.Reads (X.future t) A)
    (hr : ∀ i, X.Reads (X.future t) (R i))
    (hl : ∀ i, X.Reads (X.past t) (L i))
    (hc : ∀ᵐ ω ∂X.law, ω ∈ A → ∃ i, ω ∈ R i)
    (hd : ∀ᵐ ω ∂X.law, ω ∈ A → ω ∈ D → ∀ i, ω ∈ R i → ω ∈ L i)
    (hp : ∀ i, X.law.real (L i) ≤ ε) :
    X.law.real (A ∩ D) ≤ ε * X.law.real A := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ℤ
  let S := fun n => A ∩ R (f n)
  let T := disjointed S
  have hm : ∀ n, X.Reads (X.future t) (T n) :=
    reads_disjointed fun n => ha.inter (hr (f n))
  have he : (⋃ n, T n) =ᵐ[X.law] A := by
    unfold T
    rw [iUnion_disjointed]
    filter_upwards [hc] with ω hω
    rw [mem_iUnion]
    refine ⟨fun ⟨_,h'⟩ => h'.1,fun h' => ?_⟩
    obtain ⟨i,hi⟩ := hω h'
    obtain ⟨n,rfl⟩ := hf i
    exact ⟨n,h',hi⟩
  obtain ⟨_,hy,hi⟩ := X.clock_cut h t
  have hs := real_partition (disjoint_disjointed S) (fun n => (hm n).nullSet hy)
  have he' : X.law.real (⋃ n, T n) = X.law.real A :=
    congrArg ENNReal.toReal (measure_congr he)
  change HasSum (fun n => X.law.real (T n)) (X.law.real (⋃ n, T n)) at hs
  rw [he'] at hs
  refine real_cover (A := fun n => L (f n) ∩ T n) ?_ ?_ (hs.mul_left ε)
  · filter_upwards [he,hd] with ω hω hD h'
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hω.mpr h'.1)
    exact ⟨n,hD h'.1 h'.2 _ (disjointed_subset S n hn).2,hn⟩
  · intro n
    rw [(hl (f n)).indep (hm n) hi]
    exact mul_le_mul_of_nonneg_right (hp _) measureReal_nonneg

end Diagram

end TetrominoDeposition.Ages
