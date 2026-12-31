/-
Le Chen. T:sh-order, I10f. Interior slots and independent exterior alternatives. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofPositive
public import TetrominoDeposition.Sh.UprightLocalProofTravel

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

open ProbabilityTheory

structure Slots (e T : Time) where
  atTime : ℕ → Time
  lower : ∀ i, e < atTime i
  upper : ∀ i, atTime i < T
  next : ∀ i, atTime i < atTime (i+1)

variable {e T : Time}

lemma slots (h : e < T) : Nonempty (Slots e T) := by
  obtain ⟨u,hu,hT⟩ := exists_between h
  have grow (r : Ioo e T) : ∃ s : Ioo e T, r.val < s.val := by
    obtain ⟨s,hs,hs'⟩ := exists_between r.property.2
    exact ⟨⟨s,r.property.1.trans hs,hs'⟩,hs⟩
  choose f hf using grow
  let σ : ℕ → Ioo e T := Nat.rec ⟨u,hu,hT⟩ (fun _ x => f x)
  exact ⟨fun i => (σ i).val,fun i => (σ i).property.1,fun i => (σ i).property.2,
    fun i => hf (σ i)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {J L : Set ℤ}

def inside (σ : Slots e T) (J : Set ℤ) (R : ℤ) : Set (J → Time → ℕ) :=
  {x | ∀ i : J, x i ∈ one (σ.atTime (slotIndex R i)) (σ.atTime (slotIndex R i+1)) T}

lemma inside_meas (σ : Slots e T) (J : Set ℤ) (R : ℤ) : MeasurableSet (inside σ J R) :=
  test_forall fun i => (one_meas _ _ _).preimage (measurable_pi_apply i)

lemma inside_pos (hn : Clocks P N) (σ : Slots e T) (hJ : J.Finite) (R : ℤ) :
    0 < P {ω | siteData J (N ω) ∈ inside σ J R} := by
  let B := fun i => one (σ.atTime (slotIndex R i)) (σ.atTime (slotIndex R i+1)) T
  have h := all_pos hn.2.2.1 hJ (B := B) (fun _ => one_meas _ _ _)
    (fun _ _ => one_pos hn _ (lt_of_le_of_lt bot_le (σ.lower _)) (σ.next _) (σ.upper _))
  exact h.trans_le (measure_mono fun ω hω i => hω i i.property)

def silent (T : Time) (L : Set ℤ) : Set (L → Time → ℕ) :=
  {x | ∀ i : L, x i T = 0}

lemma silent_meas (T : Time) (L : Set ℤ) : MeasurableSet (silent T L) :=
  test_forall fun i => measurableSet_eq_fun ((measurable_pi_apply i).eval) measurable_const

lemma silence (hn : Clocks P N) (hT : 0 < T) (hL : L.Finite) :
    0 < P {ω | siteData L (N ω) ∈ silent T L} := by
  have h := all_pos hn.2.2.1 hL (B := fun _ => {x | x T = 0})
    (fun _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
    (fun i _ => silent_pos hn hT i)
  exact h.trans_le (measure_mono fun ω hω i => hω i i.property)

omit [IsProbabilityMeasure P] in
lemma heavy (hn : Clocks P N) (σ : Slots e T) (R : ℤ) (K : ℕ) :
    ∃ B : Set (({R} : Set ℤ) → Time → ℕ), MeasurableSet B ∧
      0 < P {ω | siteData {R} (N ω) ∈ B} ∧
      ∀ n, siteData {R} n ∈ B → n R (σ.atTime 0) - n R e = K := by
  let i : ({R} : Set ℤ) := ⟨R,rfl⟩
  refine ⟨{x | x i (σ.atTime 0) - x i e = K},?_,inc_pos hn R (σ.lower 0) K,fun _ h => h⟩
  have hm (t : Time) : Measurable (fun x : ({R} : Set ℤ) → Time → ℕ => x i t) :=
    (measurable_pi_apply i).eval
  exact measurableSet_eq_fun ((hm (σ.atTime 0)).sub (hm e)) measurable_const

end TetrominoDeposition.Sh.Upright.LocalBox
