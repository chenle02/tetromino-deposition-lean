/-
T:sh-order, P:sh-chord, K3. Read past and future snapshots at a deterministic cut.
-/
module

public import TetrominoDeposition.Sh.Mirror.Target
public import TetrominoDeposition.Sh.Mirror.Field

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Mirror

open Graphical Cell Landing

/-- Pad a finite set of observations by zero. -/
def traceAt (j : Label → Label) (s : Finset Time) (r : Catalogue) (u : Time) : Snapshot :=
  if u ∈ s then view j u r else 0

lemma trace_meas (j : Label → Label) (s : Finset Time) : Measurable (traceAt j s) := by
  refine Measurable.of_eval fun u => ?_
  unfold traceAt
  split
  · exact view_meas _ _
  · exact measurable_const

lemma trace_past (j : Label → Label) (s : Finset Time) (r : Catalogue)
    (hm : ∀ a, Monotone (r.1 a)) :
    traceAt j s (atCut (s.sup id) r) = traceAt j s r := by
  funext u
  unfold traceAt
  split
  · rename_i hu
    have h : u ≤ s.sup id := Finset.le_sup (f := id) hu
    funext p
    simp only [view, count, atCut, stopped, min_eq_left h]
    apply congrArg Finset.card
    exact Finset.filter_congr fun i hi => by
      simp only [ite_eq_left ((Finset.mem_range.mp hi).trans_le
        (show r.1 (j p).1 u ≤ r.1 (j p).1 (s.sup id) from hm _ h))]
  · rfl

lemma view_append (j : Label → Label) (r : Catalogue) (hm : ∀ a, Monotone (r.1 a))
    (s t : Time) (hst : s ≤ t) :
    view j t r = view j s r + view j (t-s) (resumeAt s r) := by
  funext p
  simp only [Pi.add_apply, view, count_eq, resumeAt, add_tsub_cancel_of_le hst,
    tallyAt, Finset.sum_apply]
  conv_lhs => rw [← Nat.add_sub_of_le (hm (j p).1 hst), Finset.sum_range_add]

def attach (s : Finset Time) (t : Time) (z : (Time → Snapshot) × Snapshot)
    (u : Time) : Snapshot :=
  if u = t then z.1 (s.sup id) + z.2 else z.1 u

lemma attach_meas (s : Finset Time) (t : Time) : Measurable (attach s t) := by
  refine Measurable.of_eval fun u => ?_
  unfold attach
  split
  · exact measurable_fst.eval.add measurable_snd
  · exact measurable_fst.eval

lemma attach_eq (j : Label → Label) (s : Finset Time) (t : Time) (ht : ∀ u ∈ s, u < t)
    (r : Catalogue) (h : ∀ a, r.1 a 0 = 0 ∧ Monotone (r.1 a) ∧ IsCadlag (r.1 a)) :
    attach s t (traceAt j s r, view j (t-s.sup id) (resumeAt (s.sup id) r)) =
      traceAt j (insert t s) r := by
  have hm : s.sup id ≤ t := Finset.sup_le fun u hu => (ht u hu).le
  have he : traceAt j s r (s.sup id) = view j (s.sup id) r := by
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst s
      change traceAt j ∅ r 0 = view j 0 r
      funext p
      simp [traceAt, view, count, (h _).1]
    obtain ⟨u, hu, he⟩ := Finset.exists_mem_eq_sup s hs id
    exact ite_eq_left (show s.sup id ∈ s by rw [he]; exact hu)
  funext u
  by_cases hu : u = t
  · subst u
    simp only [attach, ite_true, he]
    rw [← view_append j r (fun a => (h a).2.1) _ _ hm]
    simp [traceAt]
  simp [attach, traceAt, hu]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

/-- The history up to the new observation has a law determined by the
old history and one independent increment with its original mark law. -/
lemma trace_step (h : Inputs μ P N B) (j : Label → Label) (s : Finset Time)
    (t : Time) (ht : ∀ u ∈ s, u < t) :
    P.map (traceAt j (insert t s) ∘ recordOf N B) =
      ((P.map (traceAt j s ∘ recordOf N B)).prod
        (P.map (view j (t-s.sup id) ∘ recordOf N B))).map (attach s t) := by
  let a := s.sup id
  let X := recordOf N B
  let L := traceAt j s ∘ X
  let R := view j (t-a) ∘ resumeAt a ∘ X
  obtain ⟨hi, hd⟩ := cut_inputs h a
  have mi := hi.comp (trace_meas j s) (view_meas j (t-a))
  have hl : Measurable L := (trace_meas j s).comp (record_meas h)
  have hr : Measurable R := (view_meas j (t-a)).comp ((resume_meas a).comp (record_meas h))
  have ind : IndepFun L R P := mi.congr
    (h.1.2.1.mono fun ω hw => trace_past j s (X ω) (fun i => (hw i).2.1)) EventuallyEq.rfl
  have law : P.map R = P.map (view j (t-a) ∘ X) := (hd.comp (view_meas _ _)).map_eq
  have pair := ind.map_prod_eq_prod_map_map hl.aemeasurable hr.aemeasurable
  rw [law] at pair
  change _ = ((P.map L).prod (P.map (view j (t-a) ∘ X))).map _
  rw [← pair, Measure.map_map (attach_meas _ _) (hl.prodMk hr)]
  exact Measure.map_congr (h.1.2.1.mono fun ω hw => (attach_eq j s t ht (X ω) hw).symm)

end TetrominoDeposition.Sh.Mirror
