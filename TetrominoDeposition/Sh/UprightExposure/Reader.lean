/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts Shells.SelectedInputs.Reader for upright
payments.
-/
module

public import TetrominoDeposition.Sh.UprightExposure.Stay
public import TetrominoDeposition.Sh.UprightMeet.Window

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Shells
open Shells.Variables (Scales)
open Cell (AxisZ)
open Diameter (slab)

open Diameter (Script readSet readHistory readHistory_iff readSet_meas)

variable {X Y : AxisZ} {a b : Layer} {i : ℤ} {x : ℝ}

/-- The reward of a script. It does not depend on the records. -/
def scriptReward (s : Script) : ℝ := pay (readHistory default default s default)

lemma reward_read (a b : Layer) (s : Script) (X : AxisZ) :
    pay (readHistory a b s X) = scriptReward s := by
  simp only [scriptReward, pay, Bar.historyReward, readHistory, List.map_map, Function.comp_def,
    Diameter.readDecision, Bar.actionReward]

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
lemma reader_eq (hX : RegularAxis X) (h : BestFrom (fun p => p.Across X none a b) i x) :
    reader a b i X = x := by
  obtain ⟨⟨p, hp, hs, rfl⟩, hmax⟩ := h
  obtain ⟨s, hsX, rfl⟩ := (readHistory_iff hX).mp hp
  have hval : topReward a b i X = ((pay (readHistory a b s X) : ℝ) : EReal) := by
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
    (h : ∀ r : ℝ, (∃ p : History, p.Across X none a b ∧ p.start = i ∧ pay p = r) ↔
      ∃ q : History, q.Across Y none a b ∧ q.start = i ∧ pay q = r) :
    reader a b i X = reader a b i Y := by
  have key : ∀ {X Y : AxisZ}, RegularAxis X → RegularAxis Y →
      (∀ r : ℝ, (∃ p : History, p.Across X none a b ∧ p.start = i ∧ pay p = r) →
        ∃ q : History, q.Across Y none a b ∧ q.start = i ∧ pay q = r) →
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

lemma reader_local (a t : ℝ) (i : ℤ) :
    (Diameter.Region.mk a (a+t) univ).Local (reader (before a) (after (a+t)) i) := by
  intro X Y hX hY he
  apply reader_congr hX hY
  intro r
  have ht (s : ℝ) (hl : before a ≤ before s) (hr : after s ≤ after (a+t)) (z : Cell.Tag) :=
    he s ⟨Prod.Lex.monotone_fst _ _ hl,Prod.Lex.monotone_fst _ _ hr⟩ z (mem_univ _)
  exact ⟨fun ⟨p,hp,hw⟩ => ⟨p,Diameter.splice_persist hp (fun s hl hr e => ht s hl hr (_,e)),hw⟩,
    fun ⟨p,hp,hw⟩ => ⟨p,Diameter.splice_persist hp (fun s hl hr z => (ht s hl hr (_,z)).symm),hw⟩⟩

end TetrominoDeposition.Sh.Upright.Trace
