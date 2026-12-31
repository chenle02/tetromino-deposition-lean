/- Le Chen. Past and future on the square clocks. Adapts Mix.ZeroTails.Window and Reach.
The future records every later window so nesting holds even on irregular input records. -/
module

public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Sh.Cut

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Rays.Tail

open Graphical Cell

open Anchor

variable {Ω : Type*} {N : Ω → Counts} {a s t : Time}

def after (a : Time) (n : Counts) (s : Time) : Counts := elapsed (max s a) n

lemma after_meas (a : Time) : Measurable (after a) :=
  Measurable.of_eval fun _ => elapsed_meas _

abbrev Future (N : Ω → Counts) (a : Time) : MeasurableSpace Ω :=
  MeasurableSpace.comap (after a ∘ N) inferInstance

abbrev Past (N : Ω → Counts) (a : Time) : MeasurableSpace Ω :=
  MeasurableSpace.comap (cutCounts a ∘ N) inferInstance

lemma future_mono (has : a ≤ s) : Future N s ≤ Future N a := by
  let f := fun (V : Time → Counts) u => V (max u s)
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have e : after s ∘ N = f ∘ (after a ∘ N) := by
    funext ω u
    simp only [f, comp_apply, after, max_assoc, max_eq_left has]
  exact measurable_iff_comap_le.mp (e ▸ hf.comp (comap_measurable _))

lemma past_mono (hts : t ≤ s) : Past N t ≤ Past N s := by
  have e : cutCounts t ∘ N = cutCounts t ∘ (cutCounts s ∘ N) := by
    funext ω i u
    simp only [comp_apply,cutCounts,min_assoc,min_eq_left hts]
  exact measurable_iff_comap_le.mp (e ▸ (cutCounts_meas t).comp (comap_measurable _))

variable [MeasurableSpace Ω] {P : Measure Ω}

lemma past_le (h : Clocks P N) (s : Time) : Past N s ≤ ‹MeasurableSpace Ω› :=
  measurable_iff_comap_le.mp ((cutCounts_meas s).comp h.1)

lemma future_le (h : Clocks P N) (s : Time) : Future N s ≤ ‹MeasurableSpace Ω› :=
  measurable_iff_comap_le.mp ((after_meas s).comp h.1)

variable [IsProbabilityMeasure P]

lemma field_indep (h : Clocks P N) (s : Time) :
    IndepFun (cutCounts s ∘ N) (after s ∘ N) P := by
  let f := fun (m : Counts) (u : Time) => elapsed (u-s) m
  have hf : Measurable f := Measurable.of_eval fun _ => elapsed_meas _
  refine ((cut_same h s).1.comp measurable_id hf).congr (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [search_event h] with ω hω
  funext u i t
  have e : s + (u-s) = max u s := by
    rcases le_total s u with hsu | hus
    · rw [add_tsub_cancel_of_le hsu,max_eq_left hsu]
    · rw [tsub_eq_zero_of_le hus,add_zero,max_eq_right hus]
  change N ω i (s + (u-s+t)) - N ω i s - (N ω i (s+(u-s)) - N ω i s) =
    N ω i (max u s + t) - N ω i (max u s)
  rw [← add_assoc, e]
  have := (hω.1.1 i).2.1 (le_max_right u s)
  omega

lemma future_past (h : Clocks P N) (s : Time) {A B : Set Ω}
    (hA : MeasurableSet[Future N s] A) (hB : MeasurableSet[Past N s] B) :
    P (A ∩ B) = P A * P B := by
  have := (field_indep h s).symm
  rw [IndepFun_iff] at this
  exact this A B hA hB

lemma split_mul (h : Clocks P N) (s : Time) {A B : Set Ω}
    (hA : MeasurableSet[Future N s] A) (hB : MeasurableSet[Past N s] B) :
    P.real (A ∩ B) = P.real A * P.real B := by
  simp only [measureReal_def,future_past h s hA hB,ENNReal.toReal_mul]

end TetrominoDeposition.Sh.Rays.Tail
