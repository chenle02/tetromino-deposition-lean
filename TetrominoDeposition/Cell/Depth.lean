module

public import TetrominoDeposition.Cell.Read
public import TetrominoDeposition.Cell.Moments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {U : Flow ℕ}

/-- No launch in common across sites, and no multiple launch at a site. -/
lemma simple_rings {n : Counts} (hn : regular n) : SimpleRings n :=
  fun i t ht hj => (hn i).2.2.2.2 t ⟨ht,hj⟩

lemma reader_solution (hu : Reader U) (hc : MarkedClocks α P N B) :
    FlatSolution P N B (fun ω => flat U (N ω) (B ω)) := by
  refine ⟨read_flat hu hc.1.1 hc.2.1, ?_⟩
  filter_upwards [(depth_and_good (N := N) (P := P) hc.1).2] with ω hω
  have hpath := (hu.2 (N ω) hω (B ω)).2.2
  exact ⟨simple_rings hω.1, (hpath _).mpr rfl, fun h => (hpath h).mp⟩

lemma tail_height (hu : Reader U) (hc : MarkedClocks α P N B) (i : ℤ) (t : Time) :
    FourTail P (fun ω => flat U (N ω) (B ω) i t) (24 * (t:ℝ)) := by
  obtain ⟨hd, goodN⟩ := depth_and_good (N := N) (P := P) hc.1
  intro k
  cases k with
  | zero => simp
  | succ k =>
    have h := (hd 0 t bot_le i (k+1) (Nat.succ_pos _)).2
    simp only [NNReal.coe_zero, sub_zero] at h
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h
    filter_upwards [goodN] with ω hw
    intro he
    change 4*(k+1) ≤ U (N ω) (marks (B ω)) 0 0 t i at he
    by_contra hx
    have hmax := ((hu.2 (N ω) hw (B ω)).2.1 0 t bot_le i).2.2 k hx
    omega

lemma reader_moments (hu : Reader U) (hc : MarkedClocks α P N B) :
    Moments P (fun ω => flat U (N ω) (B ω)) := by
  intro i t
  have hm := (read_flat hu hc.1.1 hc.2.1 i t).1
  have ht := tail_height hu hc i t
  exact ⟨ht, ht.integrable hm, ht.memLp hm⟩

end TetrominoDeposition.Cell
