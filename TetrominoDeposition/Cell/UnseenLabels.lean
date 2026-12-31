/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.OneColumnMass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {K : Ω → Time → ℕ} {X : Ω → ℕ → Label L} {U V W A D Y : List (Label L)}
  {p : ZMod L → Bool} {i : ZMod L} {C : Set Ω} {h : Time} {c : ℝ}

variable {F : Ω → List (Label L)}

/-- Exact mass with the reserved labels and the ordinary labels specified. -/
lemma separate_reserved (hc : MeasurableSet C) (hm : ∀ w, MeasurableSet {ω | F ω = w})
    (hp : p i = true) (ha : ∀ z ∈ A, p z.1 = true ∧ z.1 ≠ i)
    (hl : ∀ w, (∀ z ∈ w, p z.1 = true) →
      P.real {ω | ω ∈ C ∧ F ω = w} = c * listFactor α h w) (w : List (Label 1)) :
    P.real {ω | (ω ∈ C ∧ eraseSite i (F ω) = A) ∧ reserved i (F ω) = w} =
      c * listFactor α h A * listFactor α h (atSite i w) := by
  let f := fun z : Label L => z.1 != i
  have hu : ∀ z ∈ atSite i w, z.1 = i := by
    intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    rfl
  have e : (fun z => !(f z)) = (fun z : Label L => z.1 == i) := by
    funext z
    exact Bool.not_not (z.1 == i)
  have he := filtered_lists (P:=P) (c:=c) (α:=α) (h:=h) (A:=A) (D:=atSite i w)
    (f:=f) hc hm (fun z hz => by simp [f,(ha z hz).2]) (fun z hz => by simp [f,hu z hz])
  have hg : ∀ U, U.filter f = A → U.filter (fun z => !(f z)) = atSite i w →
      P.real {ω | ω ∈ C ∧ F ω = U} = c * listFactor α h U := by
    intro U hA _h
    apply hl
    intro z hz
    by_cases hi : z.1 = i
    · exact hi ▸ hp
    · have ht : z ∈ U.filter f := List.mem_filter.mpr ⟨hz,by simp [f,hi]⟩
      exact (ha z (hA ▸ ht)).1
  have hs := he hg
  rw [e] at hs
  simpa only [and_assoc,reserved_iff,eraseSite,f] using hs

lemma forget_reserved [MeasurableSpace (List (Label L))] [MeasurableSingletonClass (List (Label L))]
    (g : MarkedClocks α P N B) (hc : MeasurableSet C) (hm : Measurable F)
    (hp : p i = true) (ha : ∀ z ∈ A, p z.1 = true ∧ z.1 ≠ i)
    (hl : ∀ w, (∀ z ∈ w, p z.1 = true) →
      P.real {ω | ω ∈ C ∧ F ω = w} = c * listFactor α h w) :
    Real.exp (-(h:ℝ)) * P.real {ω | ω ∈ C ∧ eraseSite i (F ω) = A} =
      c * listFactor α h A := by
  let E := {ω | ω ∈ C ∧ eraseSite i (F ω) = A}
  have he : MeasurableSet E :=
    hc.inter (hm (Set.to_countable {w | eraseSite i w = A}).measurableSet)
  have hY : ∀ w, MeasurableSet {ω | reserved i (F ω) = w} :=
    fun w => hm (Set.to_countable {V | reserved i V = w}).measurableSet
  have ht := atom_sum (P:=P) (f:=reserved i ∘ F) he hY
  rw [show P.real {ω | ω ∈ C ∧ eraseSite i (F ω) = A} = _ from ht,← tsum_mul_left]
  calc
    _ = ∑' w : List (Label 1), c * listFactor α h A * wordMass α h w := by
      apply tsum_congr
      intro w
      dsimp only [E,comp_apply,Set.mem_ofPred_eq]
      rw [separate_reserved hc (fun w => hm (measurableSet_singleton w)) hp ha hl,
        ← factor_reserved i]
      ring
    _ = _ := by rw [tsum_mul_left,one_column_mass g,mul_one]

end Competition

end TetrominoDeposition.Cell
