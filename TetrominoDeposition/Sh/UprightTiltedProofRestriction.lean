/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Read the closed slab
on the original clock record. Reuses Sh.UprightSlabCostsProofRestrict and
Sh.UprightSlabCostsProofSlabEvent, in the present namespace.
-/
module

public import TetrominoDeposition.Sh.UprightSlabCostsProofLowerBins
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Shells.Diameter.ReadSite
public import TetrominoDeposition.Shells.Costs.Steep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

open Slab
open Diameter (Visible Region readHistory readSet readSet_meas readHistory_iff readHistory_valid
  read_start read_finish)

/-- The stamps of a script depend on the clocks. Its tags and moves,
and hence its reward, are fixed. -/
lemma cost_visible {c d : Layer} (i j : ℤ) (w : ℝ) {R : Set ℝ} (hR : MeasurableSet R) :
    Visible (id : AxisZ → AxisZ) fun X => ∃ p, Endpoints X none c d i j p ∧ cost w p ∈ R := by
  have hm (s : Diameter.Script) : Measurable (fun X => cost w (readHistory c d s X)) := by
    simp only [cost, pay, Bar.historyReward, History.duration, readHistory, List.map_map,
      Function.comp_def, Diameter.readDecision, Bar.actionReward]
    exact measurable_const
  have H : Visible (id : AxisZ → AxisZ) fun X =>
      ∃ s, X ∈ readSet c d s ∧ ((readHistory c d s X).start = i ∧
        (readHistory c d s X).finish = j) ∧ cost w (readHistory c d s X) ∈ R := by
    refine Visible.ex fun s => Visible.and (Visible.of_meas (readSet_meas c d s))
      (Visible.of_meas ?_)
    exact (((read_start c d s) (measurableSet_singleton i)).inter
      ((read_finish c d s) (measurableSet_singleton j))).inter (hm s hR)
  refine H.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨s,hs,hij,hr⟩
    exact ⟨_, ⟨readHistory_valid hX hs,hij⟩,hr⟩
  · rintro ⟨p,⟨hp,hij⟩,hr⟩
    obtain ⟨s,hs,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨s,hs,hij,hr⟩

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

end TetrominoDeposition.Sh.Upright.TiltedPanel
