/- Le Chen. D1–D3, IV.1. The script length counts every ordinary decision. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.PartsTarget
public import TetrominoDeposition.Shells.Interior.CylRead

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined

open Graphical Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)

/-- One confined square connection, with both endpoint sites prescribed. -/
def link (c d : Layer) (J : Set ℤ) (i j : ℤ) (v K : ℝ) (X : AxisZ) : Prop :=
  ∃ h : History, Endpoints X none c d i j h ∧ h.Confined none J ∧ cost v h ≤ K

private lemma observed (c d : Layer) (s : Script) : Observed id (readHistory c d s) :=
  ⟨read_start c d s,read_finish c d s,
    (measurable_of_countable (fun i : ℤ => (i:ℝ))).comp (read_reward c d s),
    fun _ hu => read_site c d s hu⟩

private lemma script_cost (c d : Layer) (s : Script) (X : AxisZ) (v : ℝ) :
    cost v (readHistory c d s X) = v * (time d - time c) - (s.2.length : ℝ) := by
  simp only [Refill.cost,History.duration,Anchor.pay,readHistory,List.length_map]

/-- Adapt Diameter.Visible.path to use the length of the script.
Its ordinary reward can differ from the square reward. -/
theorem link_read (c d : Layer) (J : Set ℤ) (i j : ℤ) (v K : ℝ) :
    ∃ E, Reads (link c d J i j v K) E := by
  have h : Visible id (fun X => ∃ s : Script,
      X ∈ readSet c d s ∧ (readHistory c d s X).start = i ∧
      (readHistory c d s X).finish = j ∧
      Interior.Probed c d J X (readHistory c d s X) ∧
      v * (time d - time c) - (s.2.length : ℝ) ≤ K) := by
    refine Visible.ex fun s => ?_
    have hs := observed c d s
    exact (Visible.of_meas (readSet_meas c d s)).and
      ((Visible.of_meas (measurableSet_eq_fun hs.start measurable_const)).and
        ((Visible.of_meas (measurableSet_eq_fun hs.finish measurable_const)).and
          ((Interior.cyl_probed measurable_id hs c d J).and (Visible.const _))))
  change Visible id (link c d J i j v K)
  refine h.congr fun X hx => ⟨?_,?_⟩
  · rintro ⟨s,hr,hi,hj,hc,hk⟩
    have hp := readHistory_valid (X := X) hx hr
    exact ⟨_,⟨hp,hi,hj⟩,(Interior.cyl_confines_iff hx hp).mpr hc,
      by rw [script_cost]; exact hk⟩
  · rintro ⟨p,⟨hp,hi,hj⟩,hc,hk⟩
    obtain ⟨s,hr,rfl⟩ := (readHistory_iff hx).mp hp
    rw [script_cost] at hk
    exact ⟨s,hr,hi,hj,(Interior.cyl_confines_iff hx hp).mp hc,hk⟩

theorem link_local {c d : Layer} {J : Set ℤ} {i j : ℤ} {v K : ℝ} {E : Set AxisZ}
    (he : Reads (link c d J i j v K) E) :
    (Region.mk (time c) (time d) J).Local (fun X => X ∈ E) := by
  intro X Y hx hy h
  apply propext
  change X ∈ E ↔ Y ∈ E
  rw [he.2 X hx,he.2 Y hy]
  constructor
  · rintro ⟨p,⟨hp,hi,hj⟩,hc,hk⟩
    exact ⟨p,⟨Interior.cyl_persist hp hc h,hi,hj⟩,hc,hk⟩
  · rintro ⟨p,⟨hp,hi,hj⟩,hc,hk⟩
    exact ⟨p,⟨Interior.cyl_persist hp hc (fun t ht z hz => (h t ht z hz).symm),hi,hj⟩,hc,hk⟩

end TetrominoDeposition.Sh.Crossing.Confined
