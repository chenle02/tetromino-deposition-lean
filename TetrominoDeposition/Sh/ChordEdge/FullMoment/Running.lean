/-
Le Chen. P:sh-chord B5. Uniformly bounded running supremum and the right-edge moment argument.
Supremum estimate adapted from Cell/Edge/Moments. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.FullMoment.Decay
public import TetrominoDeposition.Sh.ChordEdge.JoiningProof
public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.Closure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.FullMoment

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M C L c q b ε η d δ A H u a s : ℝ} {n k m : ℕ} {t : Time}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
/-- D. Above a fixed cutoff each member of the supremum is at most half of K(T). One bounded
interval controls all the other members. -/
theorem bounded (hs : Sizes μ P N B v) (hn : SmallNorm μ P N B v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → K μ P N B v T ≤ C := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (hn (1/2) (by norm_num))
  obtain ⟨A,hA⟩ := (hs (max 1 u) (le_max_left _ _)).1
  refine ⟨max 1 A,le_max_left _ _,?_⟩
  intro T _
  let L := K μ P N B v T
  have hL : 1 ≤ L := le_max_left _ _
  have hm : sSup (sizeAt μ P N B v '' Icc 1 T) ≤ max A (L/2) := by
    refine Real.sSup_le ?_ (le_trans (by linarith : 0 ≤ L/2) (le_max_right _ _))
    rintro _ ⟨r,⟨hr,hT⟩,rfl⟩
    rcases le_total r (max 1 u) with h | h
    · exact le_trans (hA ⟨r,⟨hr,h⟩,rfl⟩) (le_max_left _ _)
    have hp := zero_lt_one.trans_le hr
    have hM : 0 ≤ (1/2:ℝ) * scale μ P N B v T r :=
      mul_nonneg (by norm_num) (zero_le_one.trans (Boxes.scale_one hr))
    obtain ⟨hx,hy⟩ := hu r ((le_max_right _ _).trans h) T hT
    have hb : pairNorm μ P N B v r ≤ 1/2 * scale μ P N B v T r :=
      max_le ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal hM))
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hy).trans_eq (ENNReal.toReal_ofReal hM))
    refine le_trans ?_ (le_max_right _ _)
    unfold sizeAt
    refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp.le _)).trans_eq ?_
    change r ^ (-(1/16) : ℝ) * (1/2 * (L*r^(1/16:ℝ))) = L/2
    have he : r^(-(1/16):ℝ) * r^(1/16:ℝ) = 1 := by rw [← Real.rpow_add hp]; simp
    calc
      _ = L/2 * (r^(-(1/16):ℝ) * r^(1/16:ℝ)) := by ring
      _ = _ := by rw [he,mul_one]
  have hb : L ≤ max (max 1 A) (L/2) := by
    rw [max_assoc]
    exact max_le_max le_rfl hm
  exact (le_max_iff.mp hb).resolve_right (by linarith)

/-- The two supporting slopes supply the join and the small square
through B2 and B4, with B1 and B3 discharged in the same universe. -/
theorem right (hμ : 0 < chordClock μ) (hc : Inputs μ P N B)
    (h₁ : IsChordSlope (chordSpeed μ P N B) 1)
    (h₂ : ∃ p < 1, IsChordSlope (chordSpeed μ P N B) p) :
    DecayAndBound μ P N B (chordSpeed μ P N B 0) := by
  have hs := Boxes.sizes hμ hc
  obtain ⟨d,hd,_,_,hj⟩ := choicesAndJoin.2 μ hμ Ω P N B hc h₁ h₂
  have hf := (twoOutputsFromBoxes boxes choicesAndJoin μ hμ Ω P N B hc h₁ h₂).2
  have hn := small hμ hc hs hf hd hj
  exact ⟨fun _ hε => together hs hn hε,bounded hs hn⟩

end TetrominoDeposition.Sh.ChordEdge.FullMoment
