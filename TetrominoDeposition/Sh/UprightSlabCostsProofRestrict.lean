/-
Le Chen. T:sh-order, I10e. P:sh-bar-count III.3. Book, Chapter 20. Return the event to
the original closed slab of clocks.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsProofSlabEvent
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Slab

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {A : Set AxisZ} {e : Time} {T : ℝ}

def strip (e : Time) (T : ℝ) : Diameter.Region :=
  ⟨-((e : ℝ)+T),-((e : ℝ)+T)+T,univ⟩

lemma local_clocks (hloc : (strip e T).Local (fun X => X ∈ A)) {n m : Counts}
    (hn : regular n) (hm : regular m)
    (h : ∀ i (t : Time), e ≤ t → (t : ℝ) ≤ (e : ℝ)+T → (ring n i t ↔ ring m i t)) :
    Anchor.axis n ∈ A ↔ Anchor.axis m ∈ A := by
  apply Iff.of_eq
  apply hloc _ _ (Anchor.axis_regular hn) (Anchor.axis_regular hm)
  intro t ht z _
  change t ∈ Icc (-((e:ℝ)+T)) (-((e:ℝ)+T)+T) at ht
  let s : Time := ⟨-t, by linarith [ht.2,e.coe_nonneg]⟩
  have hs : e ≤ s := by change (e:ℝ) ≤ -t; linarith [ht.2]
  have hs' : (s:ℝ) ≤ (e:ℝ)+T := by change -t ≤ _; linarith [ht.1]
  rw [show t = -(s:ℝ) from (neg_neg t).symm, Anchor.launch_pre hn, Anchor.launch_pre hm,
    h _ s hs hs']

omit [MeasurableSpace Ω] in
/-- All ages in the slab are nonpositive, so its launches come entirely
from the second clock. This remains true at age zero. -/
lemma on_second (hloc : (strip e T).Local (fun X => X ∈ A)) {w : Ω × Ω}
    (hw : RegularAxis (two N w)) (hn : regular (N w.2)) :
    two N w ∈ A ↔ Anchor.axis (N w.2) ∈ A := by
  apply Iff.of_eq
  apply hloc _ _ hw (Anchor.axis_regular hn)
  intro t ht z _
  have ht' : t ≤ -((e:ℝ)+T)+T := ht.2
  have ht0 : t ≤ 0 := by linarith [e.coe_nonneg]
  simp only [Launch,ite_eq_right (not_lt.mpr ht0)]
  rfl

lemma restrict_failure (hn : Clocks P N) (hA : MeasurableSet A)
    (hloc : (strip e T).Local (fun X => X ∈ A)) :
    P.real {ω | Anchor.axis (N ω) ∉ A} ≤
      (P.prod P).real {w | two N w ∉ A} := by
  have hm : MeasurableSet {ω | Anchor.axis (N ω) ∉ A} :=
    (hn.1 (Anchor.axis_meas hA)).compl
  have he : P.real {ω | Anchor.axis (N ω) ∉ A} =
      (P.prod P).real {w | Anchor.axis (N w.2) ∉ A} :=
    ((measurePreserving_snd (μ := P) (ν := P)).measureReal_preimage
      hm.nullMeasurableSet).symm
  rw [he]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [(model hn).regular,
    (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae
      (Graphical.regular_ae hn)] with w hw hreg hout hin
  exact hout ((on_second hloc hw hreg).mp hin)

/-- The countable local event has the same probability on every
rate-one clock space, by the coordinate laws and independence. -/
lemma clock_failure (hn : Clocks P N) {Ω' : Type u} [MeasurableSpace Ω']
    {Q : Measure Ω'} {N' : Ω' → Counts} (hn' : Clocks Q N') (hA : MeasurableSet A) :
    Q.real {ω | Anchor.axis (N' ω) ∉ A} = P.real {ω | Anchor.axis (N ω) ∉ A} := by
  have h : IdentDistrib N N' P Q := Cell.independent_family hn.2.2.1 hn'.2.2.1
    (fun _ => hn.1.eval) (fun _ => hn'.1.eval) (fun i => Cell.site_law hn hn' i i)
  have hm := (Anchor.axis_meas hA).compl
  exact (map_measureReal_apply hn'.1 hm).symm.trans
    (by rw [← h.map_eq]; exact map_measureReal_apply hn.1 hm)

end TetrominoDeposition.Sh.Upright.Slab
