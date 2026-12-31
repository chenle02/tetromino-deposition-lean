/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Measurable best scores for exterior pieces.
Adapted from Exchange.OptionsPrices with the normalized action reward on each script. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofTranslate
public import TetrominoDeposition.Exchange.OptionsPrices
public import TetrominoDeposition.Shells.Diameter.Read
public import TetrominoDeposition.Shells.Count.ReadWindow
public import TetrominoDeposition.Exchange.OptionsEnter

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice

open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ)
open Shells.Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid
  read_start read_finish readDecision)
open Exchange.PriceRead (only only_iff only_finite arrive_finite finite readable readable_meas sum_meas)
variable {a c : Layer} {I T : ℤ → WithBot ℝ} {X Y : AxisZ}

def scores (a c : Layer) (I T : ℤ → WithBot ℝ) (X : AxisZ) : Set ℝ :=
  {s | ∃ p, p.Across X none a c ∧ scored (Faces I T) p s}

def value (a c : Layer) (I T : ℤ → WithBot ℝ) (i : Script) (X : AxisZ) : ℝ :=
  (I (readHistory a c i X).start).unbotD 0 + (T (readHistory a c i X).finish).unbotD 0 +
    pay (readHistory a c i X)

open scoped Classical in
/-- The best score, with ⊥ for no path and ⊤ for unbounded scores. -/
def top (a c : Layer) (I T : ℤ → WithBot ℝ) (X : AxisZ) : EReal :=
  ⨆ i : Script, if X ∈ readable a c I T i then ((value a c I T i X : ℝ) : EReal) else ⊥

lemma read_pay (a c : Layer) (i : Script) :
    Measurable (fun X => pay (readHistory a c i X)) := by
  simp only [pay,Bar.historyReward,readHistory,List.map_map,Function.comp_def,readDecision,
    Bar.actionReward]
  exact measurable_const

lemma value_meas (i : Script) : Measurable (value a c I T i) :=
  (((measurable_of_countable fun k : ℤ => (I k).unbotD 0).comp (read_start a c i)).add
    ((measurable_of_countable fun k : ℤ => (T k).unbotD 0).comp (read_finish a c i))).add
    (read_pay a c i)

lemma top_meas : Measurable (top a c I T) := by
  classical
  exact Measurable.iSup fun i => Measurable.ite (readable_meas i)
    (measurable_coe_real_ereal.comp (value_meas i)) measurable_const

lemma readable_scores (hX : RegularAxis X) {i : Script} (h : X ∈ readable a c I T i) :
    value a c I T i X ∈ scores a c I T X := by
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp h.2.1
  obtain ⟨w,hw⟩ := WithBot.ne_bot_iff_exists.mp h.2.2
  refine ⟨_,readHistory_valid hX h.1,u+w,⟨u,w,hu.symm,hw.symm,rfl⟩,?_⟩
  simp only [value,← hu,← hw,WithBot.unbotD_coe]

lemma scores_readable (hX : RegularAxis X) {s : ℝ} (h : s ∈ scores a c I T X) :
    ∃ i, X ∈ readable a c I T i ∧ value a c I T i X = s := by
  obtain ⟨p,hp,_,⟨u,w,hu,hw,rfl⟩,rfl⟩ := h
  obtain ⟨i,hi,rfl⟩ := (readHistory_iff hX).mp hp
  refine ⟨i,⟨hi,by rw [hu]; exact WithBot.coe_ne_bot,by rw [hw]; exact WithBot.coe_ne_bot⟩,?_⟩
  simp only [value,hu,hw,WithBot.unbotD_coe]

lemma top_eq (hX : RegularAxis X) :
    top a c I T X = sSup ((fun s : ℝ => (s : EReal)) '' scores a c I T X) := by
  classical
  refine le_antisymm (iSup_le fun i => ?_) (sSup_le ?_)
  · split_ifs with h
    · exact le_sSup ⟨_,readable_scores hX h,rfl⟩
    · exact bot_le
  · rintro _ ⟨s,hs,rfl⟩
    obtain ⟨i,hi,rfl⟩ := scores_readable hX hs
    refine le_iSup_of_le i ?_
    rw [ite_eq_left hi]

/-- Finitely many starts with a price give finitely many scores. -/
lemma scores_finite (hf : FiniteSearch X) (hI : {k | I k ≠ ⊥}.Finite) :
    (scores a c I T X).Finite := by
  have h : (⋃ k ∈ {k | I k ≠ ⊥}, {p : History | p.Across X none a c ∧ p.start = k}).Finite :=
    hI.biUnion fun k _ => hf none a c k
  refine (h.image fun p : History =>
    (I p.start).unbotD 0 + (T p.finish).unbotD 0 + pay p).subset ?_
  rintro _ ⟨p,hp,_,⟨u,w,hu,hw,rfl⟩,rfl⟩
  refine ⟨p,mem_iUnion₂.mpr ⟨p.start,?_,hp,rfl⟩,?_⟩
  · change I p.start ≠ ⊥
    rw [hu]; exact WithBot.coe_ne_bot
  · simp only [hu,hw,WithBot.unbotD_coe]

lemma top_maximum (hX : RegularAxis X) (hf : FiniteSearch X) (hI : {k | I k ≠ ⊥}.Finite) :
    Shells.Best (scores a c I T X) (finite (top a c I T X)) := by
  rw [top_eq hX]
  rcases (scores a c I T X).eq_empty_or_nonempty with h | h
  · exact .inl ⟨h,by simp [h,finite]⟩
  · obtain ⟨r,hr,hm⟩ := (scores_finite (T := T) (a := a) (c := c) hf hI).exists_maximalFor id _ h
    have hg : IsGreatest (scores a c I T X) r := ⟨hr,fun s hs => by
      by_contra! hh
      exact absurd (hm hs hh.le) (not_le.mpr hh)⟩
    refine .inr ⟨r,hg,?_⟩
    have e : sSup ((fun s : ℝ => (s : EReal)) '' scores a c I T X) = (r : EReal) := by
      refine IsLUB.sSup_eq (IsGreatest.isLUB ⟨⟨r,hr,rfl⟩,?_⟩)
      rintro _ ⟨s,hs,rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hg.2 hs)
    rw [e,finite,ite_eq_right (by simp)]
    simp

/-- A path between two layers reads only the launches between them. -/
lemma scores_congr (h : ∀ t, a ≤ before t → after t ≤ c → ∀ z, Launch X t z ↔ Launch Y t z) :
    scores a c I T X = scores a c I T Y := by
  have e : ∀ p : History, p.Across X none a c ↔ p.Across Y none a c := fun p =>
    ⟨fun hp => Diameter.splice_persist hp fun t h1 h2 e => h t h1 h2 _,
      fun hp => Diameter.splice_persist hp fun t h1 h2 e => (h t h1 h2 _).symm⟩
  ext s
  simp only [scores,e]

end TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice
