/-
Le Chen. Removing exits from a finite comparison on the line. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.InsideBoxes

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {n : Counts} {B : Bits} {t : Time} {i j y : ℤ} {p : Race}
  {u a b : ℝ} {w : List Launch} {q k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

def exitSet (p : Race) (t : Time) (N : Ω → Counts) (M : Ω → Bits) (q : ℕ) : Set Ω :=
  {ω | exits p t q (N ω) (M ω)}

lemma supplied_meas (h : MarkedClocks α P N M)
    (d : ℤ) (L : ℕ) [NeZero L] (t : Time) (F : List Launch → ℝ) :
    Measurable (fun ω => F (supplied d L (N ω) (M ω) t)) := by
  obtain ⟨mk,hx,_⟩ := (lineWordLaw L).2 α Ω P _ _ (shifted_inputs h d)
  exact (readAt_meas (L:=L) (fun w => F (w.map (decode d)))).comp (((measurable_pi_apply t).comp mk).prodMk hx.1)

lemma packet_set (h : MarkedClocks α P N M) (t : Time) (q : ℕ)
    (S : List Launch → Prop) :
    MeasurableSet {ω | S (packet t q (N ω) (M ω))} := by
  let F := fun w => if S w then (1:ℝ) else 0
  have hf := supplied_meas h (-q : ℤ) (2*q+2) t F
  have he : {ω | S (packet t q (N ω) (M ω))} =
      (fun ω => F (packet t q (N ω) (M ω))) ⁻¹' {1} := by
    ext ω
    by_cases e : S (packet t q (N ω) (M ω)) <;> simp [F,e]
  rw [he]
  exact hf (measurableSet_singleton (1:ℝ))

lemma exit_meas (h : MarkedClocks α P N M) (p : Race) (t : Time) (q : ℕ) :
    MeasurableSet (exitSet p t N M q) :=
  packet_set h t q (fun w => ¬ inside (-q : ℤ) (2*q+2) p w)

def someExit (y : ℤ) (u : ℝ) (t : Time) (N : Ω → Counts) (M : Ω → Bits) (q : ℕ) :=
  {ω | ∃ b, ω ∈ exitSet (runPair y u b) t N M q}

lemma someExit_meas (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u : ℝ) (q : ℕ) :
    MeasurableSet (someExit y u t N M q) :=
  packet_set h t q (fun w => ∃ b, ¬ inside (-q : ℤ) (2*q+2) (runPair y u b) w)

lemma exit_prob (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (u : ℝ) :
    Tendsto (fun q => P.real (someExit y u t N M q)) atTop (𝓝 0) := by
  let E := someExit y u t N M
  have hm (q : ℕ) : MeasurableSet (E q) := someExit_meas h t y u q
  let f := fun q => (E q).indicator (1 : Ω → ℝ)
  have hf : Tendsto (fun q => ∫ ω, f q ω ∂P) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun q => (measurable_const.indicator (hm q)).aestronglyMeasurable)
      (integrable_const _)
    · intro q
      apply Eventually.of_forall
      intro ω
      by_cases e : ω ∈ E q
      · rw [indicator_of_mem e]
        exact (norm_one : ‖(1:ℝ)‖ = 1).le
      · rw [indicator_of_notMem e,norm_zero]
        exact zero_le_one
    · filter_upwards [search_event h.1] with ω hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventual_inside hw.1 y t] with q hq
      have hn : ω ∉ E q := by
        rintro ⟨b,hb⟩
        exact (hq (M ω) u b).1 hb
      exact (indicator_of_notMem hn _).symm
  rw [integral_zero] at hf
  exact hf.congr' (Eventually.of_forall fun q => integral_indicator_one (hm q))

end Competition

end TetrominoDeposition.Cell
