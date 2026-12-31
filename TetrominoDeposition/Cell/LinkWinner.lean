/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.TerminalTests
public import TetrominoDeposition.Cell.ExitStepClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma link_winner (hc : MarkedClocks α P N M) (u d : Time) (y : ℤ)
    (p : ℝ) (U : Finset ℝ) (e : ℝ) :
    let v := velocity P N (marks ∘ M)
    let J := selectedSite N M u d y p
    ∀ᵐ ω ∂P, ω ∉ linkBad N M v u d y e (insert p U) →
      ∃ k ∈ weightsAt (N ω) (marks (M ω)) u (u+d) (J ω) y,
        (d:ℝ)*v p-e ≤ (k:ℝ)+p*((J ω:ℝ)-y) ∧
        ∀ w ∈ U, (k:ℝ)+w*((J ω:ℝ)-y) ≤ (d:ℝ)*v w+e := by
  intro v J
  filter_upwards [search_event hc.1] with ω hn hs
  obtain ⟨k,hk,hk',hw⟩ := chosen_weight hn.1 hn.2 (marks (M ω)) u d y p
  refine ⟨k,hk,?_,?_⟩
  · rw [show (k:ℝ)+p*((J ω:ℝ)-y) = _ from hk']
    have h := (abs_le.mp (passed_link hs (Finset.mem_insert_self _ _))).1
    unfold linkError at h
    linarith only [h]
  intro w hw'
  refine (hw w).trans ?_
  exact sub_le_iff_le_add'.mp
    (abs_le.mp (passed_link hs (Finset.mem_insert_of_mem hw'))).2

lemma four_tests (hc : MarkedClocks α P N M) (hf : LinkTail P N M V e B D)
    (hd : 1 ≤ (d:ℝ)) (hB : (d:ℝ) ≤ B) (u : Time) (y : ℤ)
    {U : Finset ℝ} (hu : ∀ w ∈ U, |w| ≤ V+1) (hU : U.card ≤ 3)
    (hp : p ∈ Icc (-V) V) (hD : 0 ≤ D) :
    P.real (linkBad N M (velocity P N (marks ∘ M)) u d y e (insert p U)) ≤ 4*D := by
  have hi : ∀ w ∈ insert p U, |w| ≤ V+1 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact (abs_le.mpr hp).trans (by linarith)
    exact hu w hw
  have hj : (insert p U).card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
  exact (link_tests hc hf hd hB u y hi).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hD)

end Chord

end TetrominoDeposition.Cell
