/-
Le Chen. A countable list of candidates and measurable site probes. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.ReadOccurrence

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

abbrev Action := Occurrence × ℤ
abbrev Script := ℤ × List Action

def readDecision (X : AxisZ) (e : Action) : Decision :=
  ⟨after (e.1.stamp X),some e.1.tag,e.2⟩

def readHistory (a b : Layer) (i : Script) (X : AxisZ) : History :=
  ⟨a,b,i.1,i.2.map (readDecision X)⟩

lemma read_post (e : Action) : LayerRead (fun X => (readDecision X e).post) :=
  layer_after e.1.stamp_meas

private lemma length_meas (l : List Action) {c : AxisZ → Layer} (hc : LayerRead c) :
    Measurable (fun X =>
      ((l.map (readDecision X)).takeWhile (fun d => decide (d.post ≤ c X))).length) := by
  induction l with
  | nil => exact measurable_const
  | cons e l ih =>
    have he := (read_post e).le hc
    let k (X : AxisZ) := ((l.map (readDecision X)).takeWhile
      (fun d => decide (d.post ≤ c X))).length
    have hm : Measurable (fun X => if (readDecision X e).post ≤ c X then k X + 1 else 0) :=
      Measurable.ite he ((measurable_of_countable Nat.succ).comp ih) measurable_const
    convert! hm using 1
    funext X
    by_cases h : (readDecision X e).post ≤ c X <;> simp [h,k]

lemma read_start (a b : Layer) (i : Script) :
    Measurable (fun X => (readHistory a b i X).start) := measurable_const

lemma read_site (a b : Layer) (i : Script) {c : AxisZ → Layer} (hc : LayerRead c) :
    Measurable (fun X => (readHistory a b i X).site (c X)) := by
  have he (X : AxisZ) : (readHistory a b i X).word = i.2.map Prod.snd := by
    rw [History.word,readHistory]
    exact List.map_map
  simp only [History.site,he]
  exact (measurable_of_countable (Cell.tracedSites (i.2.map Prod.snd) i.1)).comp
    (length_meas i.2 hc)

lemma read_finish (a b : Layer) (i : Script) :
    Measurable (fun X => (readHistory a b i X).finish) := read_site a b i (layer_const b)

lemma read_reward (a b : Layer) (i : Script) :
    Measurable (fun X => (readHistory a b i X).reward) := by
  simp only [History.reward,readHistory,List.map_map,Function.comp_def,readDecision,Decision.reward]
  exact measurable_const

end TetrominoDeposition.Shells.Diameter
