/-
Le Chen. T:goe-flat, L:goe-compact, step 3, measurability: the reward between two prescribed sites
over a fixed time interval is a measurable function of the clocks, up to a null set. The proof reads
it through the countable family of scripts, as `Shells.SelectedInputs.reader` does for a prescribed
output. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.CompactGrid
public import TetrominoDeposition.Shells.SelectedInputs.Reader
import TetrominoDeposition.Shells.LineInput.Closure
import TetrominoDeposition.Shells.Variables.PathSites
import Mathlib.Data.List.TakeWhile

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells
open Shells.Diameter (Script readSet readHistory readHistory_iff readSet_meas readDecision)
open Shells.SelectedInputs (scriptReward reward_read)

universe u

variable {X : AxisZ} {a b : Layer} {i j : ℤ}

/-- The last site of a script. It does not depend on the records. -/
def scriptFinish (s : Script) : ℤ :=
  Cell.tracedSites (s.2.map Prod.snd) s.1 s.2.length

/-- A valid path has taken all its steps at its last layer. -/
lemma finish_eq {o : ZeroOption} {p : History} (hp : p.Valid X o) :
    p.finish = Cell.tracedSites p.word p.start p.steps.length := by
  rw [History.finish, History.site, List.takeWhile_eq_self_iff.2]
  intro d hd
  exact decide_eq_true (hp.2.2.2.2.1 d hd).2.1

lemma finish_read (hX : RegularAxis X) {s : Script} (hs : X ∈ readSet a b s) :
    (readHistory a b s X).finish = scriptFinish s := by
  have h := (readHistory_iff hX).2 ⟨s, hs, rfl⟩
  rw [finish_eq h.1]
  simp only [scriptFinish, History.word, readHistory, List.map_map, List.length_map]
  rfl

open Classical in
/-- The value of one script between the two sites, or −∞. -/
def pairValue (a b : Layer) (i j : ℤ) (s : Script) (X : AxisZ) : EReal :=
  if (s.1 = i ∧ scriptFinish s = j) ∧ X ∈ readSet a b s then ((scriptReward s : ℝ) : EReal) else ⊥

lemma pairValue_meas (a b : Layer) (i j : ℤ) (s : Script) : Measurable (pairValue a b i j s) := by
  classical
  unfold pairValue
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases h : s.1 = i ∧ scriptFinish s = j
  · simpa only [h, true_and, and_self, ofPred_mem_eq] using readSet_meas a b s
  · simp only [h, false_and, ofPred_false, MeasurableSet.empty]

/-- The reader of the reward between two sites. -/
def pairReader (a b : Layer) (i j : ℤ) (X : AxisZ) : ℝ :=
  (⨆ s : Script, pairValue a b i j s X).toReal

lemma pairReader_meas (a b : Layer) (i j : ℤ) : Measurable (pairReader a b i j) :=
  (Measurable.iSup fun s => pairValue_meas a b i j s).ereal_toReal

/-- On a regular axis with a finite search the reader is the reward, with zero for a missing
one. -/
lemma pairReader_eq (hX : RegularAxis X) (hf : FiniteSearch X) (s t : ℝ) (i j : ℤ) :
    pairReader (before (-t)) (before (-s)) j i X = cutReward X s t i j := by
  set a := before (-t)
  set b := before (-s)
  have sub : {p | Endpoints X none a b j i p} ⊆ {p | p.Across X none a b ∧ p.start = j} :=
    fun p hp => ⟨hp.1, hp.2.1⟩
  have fin : (cutRewards X s t i j).Finite := ((hf none a b j).subset sub).image _
  have read (σ : Script) (h : (σ.1 = j ∧ scriptFinish σ = i) ∧ X ∈ readSet a b σ) :
      (scriptReward σ : ℝ) ∈ cutRewards X s t i j :=
    ⟨readHistory a b σ X, ⟨(readHistory_iff hX).2 ⟨σ, h.2, rfl⟩, h.1.1,
      (finish_read hX h.2).trans h.1.2⟩, by
        show ((readHistory a b σ X).reward : ℝ) = _
        rw [reward_read]⟩
  rcases (cutRewards X s t i j).eq_empty_or_nonempty with e | hne
  · rw [cutReward, e, Real.sSup_empty, pairReader]
    have : ⨆ σ : Script, pairValue a b j i σ X = ⊥ := by
      refine iSup_eq_bot.2 fun σ => ?_
      rw [pairValue, ite_eq_right]
      intro h
      have := read σ h
      rw [e] at this
      exact this
    rw [this, EReal.toReal_bot]
  · obtain ⟨⟨p, hp, hr⟩, hmax⟩ := (fin.isCompact).isGreatest_sSup hne
    obtain ⟨σ, hσ, rfl⟩ := (readHistory_iff hX).1 hp.1
    have hσ' : (σ.1 = j ∧ scriptFinish σ = i) ∧ X ∈ readSet a b σ :=
      ⟨⟨hp.2.1, (finish_read hX hσ).symm.trans hp.2.2⟩, hσ⟩
    have hr' : (scriptReward σ : ℝ) = cutReward X s t i j := by
      rw [← reward_read a b σ X]; exact hr
    have : ⨆ σ : Script, pairValue a b j i σ X = ((cutReward X s t i j : ℝ) : EReal) := by
      refine le_antisymm (iSup_le fun τ => ?_) (le_iSup_of_le σ ?_)
      · by_cases h : (τ.1 = j ∧ scriptFinish τ = i) ∧ X ∈ readSet a b τ
        · rw [pairValue, ite_eq_left h]
          exact EReal.coe_le_coe_iff.2 (hmax (read τ h))
        · rw [pairValue, ite_eq_right h]
          exact bot_le
      · rw [pairValue, ite_eq_left hσ', hr']
    rw [pairReader, this, EReal.toReal_coe]

variable {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {N : Ω → ℤ → ℝ≥0 → ℕ} {B : Ω → ℤ × ℕ → Bool}

omit [IsProbabilityMeasure P] in
lemma axis_meas (hm : MarkedClocks α P N B) : Measurable (wholeAxis N B) :=
  (Cell.stored_meas hm).prodMap (Cell.stored_meas hm)

/-- I_n through the reader. It is measurable at each point, and it is I_n on a regular axis. -/
def readField (X : AxisZ) (c n : ℝ) (z : Fin 4 → ℝ) : ℝ :=
  (fourLinear (fun k => pairReader (before (-(k 2 : ℝ))) (before (-(k 0 : ℝ))) (k 3) (k 1) X)
    ![n * z 0, n ^ (2 / 3 : ℝ) * z 1, n * z 2, n ^ (2 / 3 : ℝ) * z 3] -
      c * n * (z 2 - z 0)) / n ^ (1 / 3 : ℝ)

lemma readField_cont (X : AxisZ) (c n : ℝ) : Continuous (readField X c n) :=
  field_cont _ c n

lemma readField_meas (c n : ℝ) (z : Fin 4 → ℝ) : Measurable fun X => readField X c n z := by
  unfold readField fourLinear
  exact ((Finset.measurable_fun_sum _ fun e _ =>
    (pairReader_meas _ _ _ _).const_mul _).sub_const _).div_const _

/-- One full event serves all points. -/
lemma readField_ae (hα : 0 < (α : ℝ)) (hm : MarkedClocks α P N B) (c n : ℝ) :
    ∀ᵐ ω ∂P.prod P, readField (wholeAxis N B ω) c n = rescaledField (wholeAxis N B ω) c n := by
  filter_upwards [lineInput.2.2 α hα Ω P N B hm] with ω h
  funext z
  simp only [readField, rescaledField]
  congr 4
  funext k
  exact pairReader_eq h.1 h.2 _ _ _ _

end TetrominoDeposition.Goe
