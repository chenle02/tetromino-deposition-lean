/- Le Chen. D1–D3, IV.1. Observe the square cost on arbitrary subpaths. Adapted from
Shells.GainPeak. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Target
public import TetrominoDeposition.Shells.GainPeak

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

open Variables (time_mono)
open GainPeak (probe_up probe_down)

variable {X : AxisZ} {a b : Layer} {p : History} {v r : ℝ}

/-- The two surrounding probes select exactly the same decisions.
When the speed is nonpositive the square cost is always nonpositive. -/
lemma peak_iff (hX : RegularAxis X) (hp : p.Across X none a b) :
    (0 ≤ r ∧ ∀ c d, p.On none c → p.On none d → c ≤ d → cost v (p.restrict c d) ≤ r) ↔
      0 ≤ r ∧ ∀ j k, a ≤ probe a b j X → probe a b k X ≤ b →
      probe a b j X ≤ probe a b k X →
        cost v (p.restrict (probe a b j X) (probe a b k X)) ≤ r := by
  have ha : IsLayer none a := hp.2.1 ▸ hp.1.1
  have hb : IsLayer none b := hp.2.2 ▸ hp.1.2.1
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun j k h1 h2 h3 => h _ _ ⟨probe_isLayer ha hb j X,?_⟩
      ⟨probe_isLayer ha hb k X,?_⟩ h3⟩
    · rw [hp.2.1,hp.2.2]; exact ⟨h1,h3.trans h2⟩
    · rw [hp.2.1,hp.2.2]; exact ⟨h1.trans h3,h2⟩
  rintro ⟨hr,h⟩
  refine ⟨hr,fun c d hc hd hcd => ?_⟩
  have hdur : 0 ≤ time d - time c := sub_nonneg.mpr (time_mono hcd)
  rcases le_or_gt v 0 with hv | hv
  · refine le_trans ?_ hr
    have h1 : v * (time d - time c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv hdur
    exact sub_nonpos.mpr (h1.trans (Nat.cast_nonneg (p.restrict c d).steps.length))
  obtain ⟨j,h1,h2,h3⟩ := probe_down hX hp hc
  obtain ⟨k,h4,h5,h6⟩ := probe_up hX hp hd
  refine le_trans ?_ (h j k h1 h5 (h2.trans (hcd.trans h4)))
  have he : (p.restrict c d).steps = (p.restrict (probe a b j X) (probe a b k X)).steps := by
    simp only [History.restrict]
    refine List.filter_congr fun s hs => ?_
    refine decide_eq_decide.mpr (and_congr ?_ ⟨fun h => h.trans h4,h6 s hs⟩)
    rw [← not_le,← not_le]
    exact not_congr ⟨h3 s hs,fun h => h.trans h2⟩
  have h7 := time_mono h2
  have h8 := time_mono h4
  simp only [cost,History.duration,Anchor.pay,he]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (show time d - time c ≤ time (probe a b k X) - time (probe a b j X) by linarith) hv.le) le_rfl

/-- For a fixed script count the decision layers in the indicated interval. -/
lemma restrict_read (a b : Layer) (i : Script) {c d : AxisZ → Layer} (hc : LayerRead c)
    (hd : LayerRead d) :
    Measurable (fun X => ((readHistory a b i X).restrict (c X) (d X)).steps.length) := by
  simp only [History.restrict,readHistory]
  induction i.2 with
  | nil => exact measurable_const
  | cons e l ih =>
    have he : MeasurableSet {X | c X < (readDecision X e).post ∧ (readDecision X e).post ≤ d X} :=
      (hc.lt (read_post e)).inter ((read_post e).le hd)
    let k (X : AxisZ) := ((l.map (readDecision X)).filter
      fun s => decide (c X < s.post ∧ s.post ≤ d X)).length
    have hm : Measurable (fun X => if c X < (readDecision X e).post ∧
        (readDecision X e).post ≤ d X then k X + 1 else k X) :=
      Measurable.ite he (ih.add measurable_const) ih
    convert! hm using 1
    funext X
    by_cases h : c X < (readDecision X e).post ∧ (readDecision X e).post ≤ d X <;>
      simp [h,k]

end TetrominoDeposition.Sh.Crossing.Confined.Gain
