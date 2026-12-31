/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.Success
public import TetrominoDeposition.Sh.Refill.Schedule

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

namespace Schedule

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s : Schedule} {S : Scales} {d : Data} {o : Cut}
  {m : Counts} {p : Bool → History} {j : ℕ}

lemma live.section_good (h : s.live S P N d o m p j) (hN : Clocks P N)
    {G : Set Ω} (hG : MeasurableSet G) (hprob : 9/10 ≤ P.real G) :
    let Q := boxAt d S s.D o (radius j)
    ∃ H : Set Ω, MeasurableSet H ∧ 4/5 ≤ P.real H ∧ ∀ y ∈ H,
      y ∈ G ∧ good (N y) ∧ ∃ n, Q.Filled m (N y) n ∧
        Q.Encounter S n s.v s.C ∧ Q.Keep m n s.C₆ s.C₇ p := by
  obtain ⟨E,hE,he,hs⟩ := h.2.1.success h.2.2 hG hprob
  let B := {y | ¬ good (N y)}
  have hB : P B = 0 := ae_iff.mp (depth_and_good hN).2
  let F := toMeasurable P B
  have hf : P F = 0 := by rw [show F = toMeasurable P B from rfl,measure_toMeasurable,hB]
  refine ⟨E ∩ Fᶜ,hE.inter (measurableSet_toMeasurable _ _).compl,?_,?_⟩
  · have heq : E ∩ Fᶜ =ᵐ[P] E := by
      have hf' : ∀ᵐ y ∂P, y ∉ F := ae_iff.mpr (by simpa using hf)
      filter_upwards [hf'] with y hy
      simp [hy]
    rwa [measureReal_def,measure_congr heq]
  intro y hy
  obtain ⟨hg,⟨n,hn⟩,hh⟩ := hs y hy.1
  exact ⟨hg,by by_contra h';exact hy.2 (subset_toMeasurable P B h'),n,hn,hh n hn⟩

end Schedule

end TetrominoDeposition.Sh.Refill
