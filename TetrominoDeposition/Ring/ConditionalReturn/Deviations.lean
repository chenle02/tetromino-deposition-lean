/-
Le Chen. From simultaneous control to both centred random variables. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Interval
public import TetrominoDeposition.Ring.ConditionalReturn.Moments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Lift Confined Box

attribute [local instance] Lift.wordSpace Lift.wordSingleton

lemma controlled.deviations {L : ℕ} {W : List (Letter L)} (hw : Fits W)
    (x : ℤ) {z b m e : ℝ} (h : controlled z b m e W)
    (hx : |(x:ℝ)-z| ≤ b^2) (he : 0 ≤ e) :
    let Q := sSup (confinedWeights W x (b^2/16))
    |max (m - (Q:ℝ)) 0| ≤ e ∧ |run W 0 (x : ZMod L) - m| ≤ e := by
  intro Q
  obtain ⟨q,hq,hq'⟩ := h.1 x hx
  have hd : 0 ≤ b^2/16 := by positivity
  have hlow : m-e ≤ (Q:ℝ) := hq'.trans (Int.cast_le.mpr ((confined_greatest _ _ hd).2 hq))
  have hflat : (Q:ℝ) ≤ run W 0 (x : ZMod L) := confined_le_run hw x hd
  rw [abs_of_nonneg (le_max_right _ _)]
  exact ⟨max_le (by linarith only [hlow]) he,
    abs_le.mpr ⟨by linarith only [hlow,hflat],h.2 x hx⟩⟩

/-- The score and height are measurable on the countable word space.
Use the same exceptional set for the two deviations. -/
lemma at_site {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ} [NeZero L] {W : Ω → List (Letter L)} (mw : Measurable W) (hw : ∀ ω, Fits (W ω))
    {b m e q A r K : ℝ} {J : ℕ} (x : ℤ) (he : 0 < e)
    (ht : ∀ j : ℕ, J ≤ j → P.real {ω | ¬ controlled x b m (e*4^j) (W ω)} ≤
      A * Real.exp (-(r*j)))
    (hlp : ∀ X : Ω → ℝ, Measurable X →
      (∀ j : ℕ, J ≤ j → P.real {ω | e * 4^j < |X ω|} ≤ A * Real.exp (-(r*j))) →
      MemLp X (ENNReal.ofReal q) P ∧ lpNorm X (ENNReal.ofReal q) P ≤ K*e) :
    let scores := fun ω => confinedWeights (W ω) x (b^2/16)
    let Q := fun ω => sSup (scores ω)
    let H := fun ω => run (W ω) 0 (x : ZMod L)
    let X := fun ω => max (m - (Q ω:ℝ)) 0
    let Y := fun ω => H ω - m
    let d := ENNReal.ofReal q
    (∀ ω, IsGreatest (scores ω) (Q ω)) ∧ Measurable Q ∧ Measurable H ∧
      MemLp X d P ∧ MemLp Y d P ∧ lpNorm X d P + lpNorm Y d P ≤ 2*K*e := by
  intro scores Q H X Y d
  have mQ : Measurable Q :=
    (measurable_of_countable (fun w => sSup (confinedWeights w x (b^2/16)))).comp mw
  have mH : Measurable H :=
    (measurable_of_countable (fun w => run w 0 (x : ZMod L))).comp mw
  have mX : Measurable X :=
    (measurable_of_countable (fun k : ℤ => max (m - (k:ℝ)) 0)).comp mQ
  have mY : Measurable Y := mH.sub measurable_const
  have hgood (j : ℕ) (ω : Ω) (h : controlled x b m (e*4^j) (W ω)) :
      |X ω| ≤ e*4^j ∧ |Y ω| ≤ e*4^j :=
    h.deviations (hw ω) x (by simp [sq_nonneg]) (by positivity)
  obtain ⟨hX,lX⟩ := hlp X mX (fun j hj => by
    refine le_trans (measureReal_mono ?_ (measure_ne_top P _)) (ht j hj)
    intro ω high good
    exact (hgood j ω good).1.not_gt high)
  obtain ⟨hY,lY⟩ := hlp Y mY (fun j hj => by
    refine le_trans (measureReal_mono ?_ (measure_ne_top P _)) (ht j hj)
    intro ω high good
    exact (hgood j ω good).2.not_gt high)
  exact ⟨fun ω => confined_greatest (W ω) x (by positivity),mQ,mH,hX,hY,
    (add_le_add lX lY).trans_eq (by ring)⟩

end TetrominoDeposition.Ring.Returns
