module

public import TetrominoDeposition.Cell.HitLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

lemma hits_le (b : ℕ → Bool) (l n : ℕ) : hits b l n ≤ n := by
  unfold hits
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

lemma split_sum (b : ℕ → Bool) (l n : ℕ) :
    (splitCount b l n).1 + (splitCount b l n).2 = n :=
  Nat.add_sub_of_le (hits_le b l n)

lemma split_measurable (l n : ℕ) : Measurable (fun b => splitCount b l n) :=
  (hits_measurable l n).prodMk (measurable_const.sub (hits_measurable l n))

variable {ι Ω : Type*}

def totals (q : ι → ℕ × ℕ) (i : ι) := (q i).1 + (q i).2

lemma random_blocks_measurable [MeasurableSpace Ω] [Fintype ι]
    {Z : Ω → ι → ℕ} {B : Ω → ℕ → Bool} (mz : Measurable Z) (mb : Measurable B)
    (base : (ι → ℕ) → ι → ℕ) :
    Measurable (fun ω i => splitCount (B ω) (base (Z ω) i) (Z ω i)) := by
  have hm : Measurable (fun p : (ι → ℕ) × (ℕ → Bool) => fun i =>
      splitCount p.2 (base p.1 i) (p.1 i)) :=
    measurable_from_prod_countable_right fun z =>
      Measurable.of_eval fun i => split_measurable (base z i) (z i)
  exact hm.comp (mz.prodMk mb)

/-- At a prescribed output the totals, and hence the block locations,
are deterministic. The event on the right separates the two arrays. -/
lemma split_event (Z : Ω → ι → ℕ) (B : Ω → ℕ → Bool)
    (base : (ι → ℕ) → ι → ℕ) (q : ι → ℕ × ℕ) :
    (fun ω i => splitCount (B ω) (base (Z ω) i) (Z ω i)) ⁻¹' {q} =
      (Z ⁻¹' {totals q}) ∩
      (B ⁻¹' ((fun b i => hits b (base (totals q) i) (totals q i)) ⁻¹' {fun i => (q i).1})) := by
  ext ω
  simp only [mem_preimage, mem_singleton_iff, mem_inter_iff]
  constructor
  · rintro rfl
    have e : Z ω = totals (fun i => splitCount (B ω) (base (Z ω) i) (Z ω i)) :=
      funext fun i => (split_sum _ _ _).symm
    exact ⟨e, by rw [← e]; rfl⟩
  · rintro ⟨hz,hb⟩
    rw [hz]
    funext i
    simp only [splitCount, congrFun hb i]
    simp [totals]

end TetrominoDeposition.Cell
