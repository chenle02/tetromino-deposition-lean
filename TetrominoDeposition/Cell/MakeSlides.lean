/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JoinSlides

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {c ν a w x y : ℝ} {r v : Time} {o p q z : ℤ} {e : Mark}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

lemma fit_by_cuts (ht : t ≤ s) (K : Finset Time)
    (h : ∀ r ∈ Ioo t s, crosses c ν r → r ∈ K) :
    ∃ v, fits v t s (fun r => ⌊c+ν*r⌋) K := by
  induction K using Finset.induction_on generalizing t s with
  | empty => exact fit_gap ht fun r hr he => Finset.notMem_empty r (h r hr he)
  | @insert a K _ ih =>
    by_cases ha : a ∈ Ioo t s
    · obtain ⟨v,hv⟩ := ih ha.1.le (fun r hr he => (Finset.mem_insert.mp
        (h r ⟨hr.1,hr.2.trans ha.2⟩ he)).resolve_left hr.2.ne)
      obtain ⟨w,hw⟩ := ih ha.2.le (fun r hr he => (Finset.mem_insert.mp
        (h r ⟨ha.1.trans hr.1,hr.2⟩ he)).resolve_left hr.1.ne')
      exact ⟨v ++ w,fit_join ha hv hw⟩
    obtain ⟨v,hv⟩ := ih ht (fun r hr he => (Finset.mem_insert.mp
      (h r hr he)).resolve_left (fun h => ha (h ▸ hr)))
    exact ⟨v,fit_relax hv a⟩

lemma moving_plan (l : Time) (c ν : ℝ) :
    ∃ (v : SlideList) (K : Finset Time), endsBy v l ∧
      ∀ r ∈ Ioc 0 l, r ∉ K → kickAt v r = ⌊c+ν*r⌋ := by
  have h : ∃ (v : SlideList) (K : Finset Time), fits v 0 l (fun r => ⌊c+ν*r⌋) K := by
    by_cases hn : ν = 0
    · exact ⟨_,∅,fit_constant (z := ⌊c⌋) bot_le (by simp [hn]) _⟩
    obtain ⟨K,hK⟩ := crossing_list c hn l
    obtain ⟨v,hv⟩ := fit_by_cuts bot_le K hK
    exact ⟨v,K,hv⟩
  obtain ⟨v,K,hv⟩ := h
  refine ⟨v,insert l K,hv.1,?_⟩
  intro r hr hk
  rw [Finset.mem_insert,not_or] at hk
  exact hv.2.2 r ⟨hr.1,lt_of_le_of_ne hr.2 hk.1⟩ hk.2

end Chord

end TetrominoDeposition.Cell
