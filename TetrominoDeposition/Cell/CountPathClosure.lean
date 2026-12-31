/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.StickyTail
public import TetrominoDeposition.Cell.PathMassBound
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

variable {w w' : Set Time} {cs : List ℤ} {q c : ℤ} {X : ClockField}

lemma cell_depth (h : Clocks P N) (hst : s ≤ t) (y : ℤ) :
    DepthLaw P (fun ω => seek .output (N ω) {0} {-1,0,1} s t y)
      (3 * ((t : ℝ)-s)) := by
  have he := (twoSearches.2 Ω P N h).1 .output {0} {-1,0,1} s t hst y
  rw [Finset.card_singleton,show ({-1,0,1} : Finset ℤ).card = 3 by decide] at he
  norm_num at he
  exact he

theorem pathCounts : PathCounts.{v} := by
  intro α _ Ω _ P _ N B h s t hst y d a
  refine ⟨(depth_and_good h.1).2.mono fun ω hn => sticky_finite hn (B ω) hst y,?_,?_⟩
  · intro k C A
    obtain ⟨hi,he⟩ := mean_finished h hst y k
    refine ⟨hi,he.trans ?_,longSticky_meas h s t y k,?_⟩
    · rw [poissonMeasure_real_singleton,NNReal.coe_mul,NNReal.coe_sub hst]
      change 3^k * (Real.exp (-a) * a^k / k.factorial) = _
      rw [mul_pow (3:ℝ) a]
      ring
    · have hl := sticky_tail h hst y k
      rw [NNReal.coe_mul,NNReal.coe_sub hst] at hl
      exact hl
  · intro U z _ hz
    let θ := 3 + z * (2+U)
    obtain ⟨hi,hb⟩ := (cell_depth h.1 hst y).2.2.2.2 θ
    refine ⟨fun ω => Real.exp (θ * cellSearch (N ω) s t y),hi,hb,?_⟩
    filter_upwards [search_event h.1] with ω hw
    exact fun _ hu _ hf => total_mass hw.2 hst hu hz hf

end TetrominoDeposition.Cell
