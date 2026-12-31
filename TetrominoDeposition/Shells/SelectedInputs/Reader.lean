/-
Le Chen. The reader. A measurable function of the stored pair that returns, for one
output site, the greatest reward of a history between two layers whenever a greatest reward
exists. No probability. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.SelectedInputs.HeightsTarget
public import TetrominoDeposition.Shells.Diameter.Read

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.SelectedInputs

open Cell (AxisZ)
open Diameter (Script readSet readHistory readHistory_iff readSet_meas)
open Selected (Greatest)

variable {X Y : AxisZ} {a b : Layer} {i : ℤ} {x : ℝ}

/-- The reward of a script. It does not depend on the records. -/
def scriptReward (s : Script) : ℤ := (readHistory default default s default).reward

lemma reward_read (a b : Layer) (s : Script) (X : AxisZ) :
    (readHistory a b s X).reward = scriptReward s := by
  simp only [scriptReward, History.reward, readHistory, List.map_map, Function.comp_def,
    Diameter.readDecision, Decision.reward]

open Classical in
/-- The value of one script: its reward if it is a history from i, else −∞. -/
def scriptValue (a b : Layer) (i : ℤ) (s : Script) (X : AxisZ) : EReal :=
  if s.1 = i ∧ X ∈ readSet a b s then ((scriptReward s : ℝ) : EReal) else ⊥

lemma scriptValue_meas (a b : Layer) (i : ℤ) (s : Script) :
    Measurable (scriptValue a b i s) := by
  by_cases h : s.1 = i
  · have e : scriptValue a b i s = (readSet a b s).indicator
        (fun _ => ((scriptReward s : ℝ) : EReal)) + (readSet a b s)ᶜ.indicator (fun _ => ⊥) := by
      funext X
      by_cases hX : X ∈ readSet a b s
      · simp [scriptValue, h, hX]
      · simp [scriptValue, h, hX]
    rw [e]
    exact (measurable_const.indicator (readSet_meas a b s)).add
      (measurable_const.indicator (readSet_meas a b s).compl)
  · have e : scriptValue a b i s = fun _ => ⊥ := by
      funext X
      simp [scriptValue, h]
    rw [e]
    exact measurable_const

/-- The reader, extended-real valued. -/
def topReward (a b : Layer) (i : ℤ) (X : AxisZ) : EReal := ⨆ s : Script, scriptValue a b i s X

/-- The reader of the greatest reward from output site i between a and b. -/
def reader (a b : Layer) (i : ℤ) (X : AxisZ) : ℝ := (topReward a b i X).toReal

lemma topReward_meas (a b : Layer) (i : ℤ) : Measurable (topReward a b i) :=
  Measurable.iSup fun s => scriptValue_meas a b i s

lemma reader_meas (a b : Layer) (i : ℤ) : Measurable (reader a b i) :=
  (topReward_meas a b i).ereal_toReal

/-- On a regular pair the reader is the greatest reward, if there is one. -/
lemma reader_eq (hX : RegularAxis X) (h : Greatest (fun p => p.Across X none a b) i x) :
    reader a b i X = x := by
  obtain ⟨⟨p, hp, hs, rfl⟩, hmax⟩ := h
  obtain ⟨s, hsX, rfl⟩ := (readHistory_iff hX).mp hp
  have hval : topReward a b i X = (((readHistory a b s X).reward : ℝ) : EReal) := by
    refine le_antisymm (iSup_le fun s' => ?_) ?_
    · by_cases h' : s'.1 = i ∧ X ∈ readSet a b s'
      · rw [scriptValue, ite_eq_left h', ← reward_read a b s' X]
        refine EReal.coe_le_coe_iff.mpr (hmax ⟨readHistory a b s' X, ?_, h'.1, rfl⟩)
        exact (readHistory_iff hX).mpr ⟨s', h'.2, rfl⟩
      · rw [scriptValue, ite_eq_right h']
        exact bot_le
    · refine le_iSup_of_le s ?_
      have h' : s.1 = i ∧ X ∈ readSet a b s := ⟨hs, hsX⟩
      rw [scriptValue, ite_eq_left h', reward_read]
  rw [reader, hval, EReal.toReal_coe]

/-- The reader depends only on the set of rewards from i. -/
lemma reader_congr (hX : RegularAxis X) (hY : RegularAxis Y)
    (h : ∀ r : ℤ, (∃ p : History, p.Across X none a b ∧ p.start = i ∧ p.reward = r) ↔
      ∃ q : History, q.Across Y none a b ∧ q.start = i ∧ q.reward = r) :
    reader a b i X = reader a b i Y := by
  have key : ∀ {X Y : AxisZ}, RegularAxis X → RegularAxis Y →
      (∀ r : ℤ, (∃ p : History, p.Across X none a b ∧ p.start = i ∧ p.reward = r) →
        ∃ q : History, q.Across Y none a b ∧ q.start = i ∧ q.reward = r) →
      topReward a b i X ≤ topReward a b i Y := by
    intro X Y hX hY h
    refine iSup_le fun s => ?_
    by_cases h' : s.1 = i ∧ X ∈ readSet a b s
    · obtain ⟨q, hq, hqs, hqr⟩ := h (scriptReward s)
        ⟨readHistory a b s X, (readHistory_iff hX).mpr ⟨s, h'.2, rfl⟩, h'.1, reward_read a b s X⟩
      obtain ⟨s₂, hs₂, rfl⟩ := (readHistory_iff hY).mp hq
      refine le_iSup_of_le s₂ ?_
      have h₂ : s₂.1 = i ∧ Y ∈ readSet a b s₂ := ⟨hqs, hs₂⟩
      rw [reward_read] at hqr
      rw [scriptValue, ite_eq_left h', scriptValue, ite_eq_left h₂, hqr]
    · rw [scriptValue, ite_eq_right h']
      exact bot_le
  rw [reader, reader, le_antisymm (key hX hY fun r => (h r).mp) (key hY hX fun r => (h r).mpr)]

/-- The pairs on which some script from i attains the extended reader. -/
def attained (a b : Layer) (i : ℤ) : Set AxisZ :=
  ⋃ s : Script, {X | s.1 = i ∧ X ∈ readSet a b s ∧
    topReward a b i X = ((scriptReward s : ℝ) : EReal)}

lemma attained_meas (a b : Layer) (i : ℤ) : MeasurableSet (attained a b i) := by
  refine MeasurableSet.iUnion fun s => ?_
  by_cases h : s.1 = i
  · have e : {X | s.1 = i ∧ X ∈ readSet a b s ∧
        topReward a b i X = ((scriptReward s : ℝ) : EReal)} =
        readSet a b s ∩ topReward a b i ⁻¹' {((scriptReward s : ℝ) : EReal)} := by
      ext X
      simp only [h, true_and, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    rw [e]
    exact (readSet_meas a b s).inter (topReward_meas a b i (measurableSet_singleton _))
  · have e : {X | s.1 = i ∧ X ∈ readSet a b s ∧
        topReward a b i X = ((scriptReward s : ℝ) : EReal)} = ∅ := by
      ext X
      simp only [h, false_and, mem_ofPred_eq, mem_empty_iff_false]
    rw [e]
    exact MeasurableSet.empty

/-- A greatest reward is attained by a script. -/
lemma attained_of (hX : RegularAxis X) (h : Greatest (fun p => p.Across X none a b) i x) :
    X ∈ attained a b i := by
  have hx := reader_eq hX h
  obtain ⟨⟨p, hp, hs, rfl⟩, hmax⟩ := h
  obtain ⟨s, hsX, rfl⟩ := (readHistory_iff hX).mp hp
  refine mem_iUnion.mpr ⟨s, hs, hsX, ?_⟩
  refine le_antisymm (iSup_le fun s' => ?_) ?_
  · by_cases h' : s'.1 = i ∧ X ∈ readSet a b s'
    · rw [scriptValue, ite_eq_left h', ← reward_read a b s' X, ← reward_read a b s X]
      refine EReal.coe_le_coe_iff.mpr (hmax ⟨readHistory a b s' X, ?_, h'.1, rfl⟩)
      exact (readHistory_iff hX).mpr ⟨s', h'.2, rfl⟩
    · rw [scriptValue, ite_eq_right h']
      exact bot_le
  · refine le_iSup_of_le s ?_
    have h' : s.1 = i ∧ X ∈ readSet a b s := ⟨hs, hsX⟩
    rw [scriptValue, ite_eq_left h']

/-- On a regular pair in the attained set the reader is the greatest reward. -/
lemma greatest_of (hX : RegularAxis X) (h : X ∈ attained a b i) :
    Greatest (fun p => p.Across X none a b) i (reader a b i X) := by
  obtain ⟨s, hs, hsX, htop⟩ := mem_iUnion.mp h
  have hr : reader a b i X = (scriptReward s : ℝ) := by rw [reader, htop, EReal.toReal_coe]
  rw [hr]
  refine ⟨⟨readHistory a b s X, (readHistory_iff hX).mpr ⟨s, hsX, rfl⟩, hs, ?_⟩, ?_⟩
  · rw [reward_read]
  · rintro _ ⟨p, hp, hps, rfl⟩
    obtain ⟨s', hs', rfl⟩ := (readHistory_iff hX).mp hp
    have h' : s'.1 = i ∧ X ∈ readSet a b s' := ⟨hps, hs'⟩
    have hle : scriptValue a b i s' X ≤ topReward a b i X := le_iSup (fun s => scriptValue a b i s X) s'
    rw [scriptValue, ite_eq_left h', htop] at hle
    rw [reward_read]
    exact EReal.coe_le_coe_iff.mp hle

/-- Transfer of a greatest reward between two families of histories. -/
lemma Greatest.congr {U V : History → Prop}
    (h₁ : ∀ p, U p → ∃ q, V q ∧ q.start = p.start ∧ q.reward = p.reward)
    (h₂ : ∀ q, V q → ∃ p, U p ∧ p.start = q.start ∧ p.reward = q.reward)
    (h : Greatest U i x) : Greatest V i x := by
  obtain ⟨⟨p, hp, hs, rfl⟩, hmax⟩ := h
  obtain ⟨q, hq, hqs, hqr⟩ := h₁ p hp
  refine ⟨⟨q, hq, hqs.trans hs, by rw [hqr]⟩, ?_⟩
  rintro _ ⟨q', hq', hqs', rfl⟩
  obtain ⟨p', hp', hps', hpr'⟩ := h₂ q' hq'
  rw [← hpr']
  exact hmax ⟨p', hp', hps'.trans hqs', rfl⟩

end TetrominoDeposition.Shells.SelectedInputs
