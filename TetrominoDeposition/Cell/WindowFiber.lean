/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ThreeCounts
public import TetrominoDeposition.Cell.WindowHistogram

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
  {K : Ω → Time → ℕ} {X : Ω → ℕ → Label L} {U V W : List (Label L)}

def takeWindow (R : Time → ℕ) (X : ℕ → Label L) (s t : Time) :=
  chunk X (R s) (R t-R s)

omit [NeZero L] in
lemma window_fiber (R : Time → ℕ) (Y : ℕ → Label L) (hm : Monotone R) (hz : R 0 = 0)
    (hst : s ≤ t) (htT : t ≤ T) (U V W : List (Label L)) :
    (takeWindow R Y t T = U ∧ takeWindow R Y s t = V ∧ takeWindow R Y 0 s = W) ↔
    incrementTriple s t T R = countTriple W.length V.length U.length ∧
    back (U ++ V ++ W).length Y = (U ++ V ++ W).get := by
  have e := chunk_split Y R hm hz hst htT
  rw [triple_eq,← back_eq]
  unfold takeWindow
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    simp only [chunk_length,List.length_append]
    have hs := hm hst
    have ht := hm htT
    rw [show R T - R t + (R t - R s) + (R s - R 0) = R T by omega]
    exact ⟨by simp,e⟩
  · rintro ⟨⟨hs,ht,hu⟩,he⟩
    have hl : (U ++ V ++ W).length = R T := by
      have h₁ := hm hst
      have h₂ := hm htT
      rw [List.length_append,List.length_append]
      omega
    rw [hl,e] at he
    obtain ⟨hUV,hW⟩ := List.append_inj' he (by rw [chunk_length,hs])
    exact ⟨(List.append_inj hUV (by rw [chunk_length,hu])).1,
      (List.append_inj hUV (by rw [chunk_length,hu])).2,hW⟩

lemma triple_meas (s t T : Time) : Measurable (incrementTriple s t T) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)

lemma takeWindow_meas [MeasurableSpace (List (Label L))] (hk : Measurable K) (hx : Measurable X)
    (s t : Time) : Measurable (fun ω => takeWindow (K ω) (X ω) s t) :=
  group_meas hx _ _ hk.eval (hk.eval.sub hk.eval)

end Competition

end TetrominoDeposition.Cell
