/-
Le Chen. T:sh-order, I12e. Price measurability and the two price conclusions. Adapted
from Exchange.WindowsCapped. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofIntegrand

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

universe u

variable {s s' : System} {V : Pair} {A : Bool → ℝ} {H L : ℝ}

/-- Each excluded equality removes at most one relative price. -/
lemma prices_meas (s : System) :
    MeasurableSet ((data s).prices s.cut.2) := by
  set dj := (data s).right
  set da := (data s).left
  have mono (x : WithBot ℝ) {b c : ℝ} (h : b ≤ c) : x + (b:WithBot ℝ) ≤ x + (c:WithBot ℝ) := by
    gcongr
  have m1 : MeasurableSet {b : ℝ | dj s.cut.2 + (b:WithBot ℝ) < da s.cut.2} :=
    (IsLowerSet.ordConnected fun _ _ h hb => (mono _ h).trans_lt hb).measurableSet
  have m2 : MeasurableSet {b : ℝ | da (s.cut.2+1) < dj (s.cut.2+1) + (b:WithBot ℝ)} :=
    (IsUpperSet.ordConnected fun _ _ h hb => lt_of_lt_of_le hb (mono _ h)).measurableSet
  set S := {b : ℝ | dj s.cut.2 + (b:WithBot ℝ) < da s.cut.2} ∩
    {b : ℝ | da (s.cut.2+1) < dj (s.cut.2+1) + (b:WithBot ℝ)}
  set u := (data s).u s.cut.2
  set w := (data s).w s.cut.2
  have hS (r : ℝ) : (S ∩ {b | u b + r = w b}).Subsingleton := by
    have val {b : ℝ} (hb : b ∈ S) : u b = WithBot.unbotD 0 (da s.cut.2) ∧
        w b = WithBot.unbotD 0 (dj (s.cut.2+1)) + b := by
      constructor
      · change WithBot.unbotD 0 (max (da s.cut.2) (dj s.cut.2 + (b:WithBot ℝ))) = _
        rw [max_eq_left hb.1.le]
      · change WithBot.unbotD 0 (max (da (s.cut.2+1)) (dj (s.cut.2+1) + (b:WithBot ℝ))) = _
        rw [max_eq_right hb.2.le]
        have h2 : dj (s.cut.2+1) ≠ ⊥ := by
          intro e
          have := hb.2
          rw [mem_ofPred_eq,e] at this
          simp at this
        obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp h2
        rw [← hv]
        rfl
    rintro b ⟨hb,he⟩ c ⟨hc,hf⟩
    rw [mem_ofPred_eq,(val hb).1,(val hb).2] at he
    rw [mem_ofPred_eq,(val hc).1,(val hc).2] at hf
    linarith
  have e : (data s).prices s.cut.2 =
      S \ ((S ∩ {b | u b + 3/4 = w b}) ∪ (S ∩ {b | u b + -(3/4) = w b})) := by
    ext b
    constructor
    · intro h
      refine ⟨⟨h.1,h.2.1⟩,?_⟩
      rintro (⟨_,hh⟩ | ⟨_,hh⟩)
      · exact h.2.2.1 hh
      · rw [mem_ofPred_eq] at hh
        exact h.2.2.2 (show w b + 3/4 = u b by linarith)
    · rintro ⟨hb,he⟩
      refine ⟨hb.1,hb.2,fun k => he (.inl ⟨hb,k⟩),?_⟩
      intro k
      change w b + 3/4 = u b at k
      exact he (.inr ⟨hb,show u b + -(3/4) = w b by linarith⟩)
  rw [e]
  exact (m1.inter m2).diff (((hS _).finite.union (hS _).finite).measurableSet)

/-- X^L is the integral of the normalized integrand over relative prices. -/
lemma capped_priced (hs : Admissible s) (L : ℝ) : (data s).XL s.cut.2 L = ∫ β, priced s L β := by
  unfold CutData.XL
  rw [← integral_indicator (prices_meas s)]
  simp only [integrand_priced hs]
  exact integral_sub_right_eq_self _ _

/-- Equality in normalized prices. -/
theorem Match.XL (h : Match s s' V L A H) (paths : UprightPaths.{u}) :
    (data s').XL s'.cut.2 L = (data s).XL s.cut.2 L := by
  rw [capped_priced h.good,capped_priced h.good']
  congr 1
  funext β
  unfold priced
  split_ifs with hb
  · obtain ⟨b1,b2⟩ := abs_le.mp hb
    have hL := h.pos
    exact core_near (t := -(3*L)) hL (by linarith) (level_near paths h (by linarith) true)
      (level_near paths h (by linarith) false) (level_finite h.good _ _) (level_finite h.good _ _)
      (level_finite h.good' _ _) (level_finite h.good' _ _)
  · rfl

theorem capped_eq (units : PriceUnits) (hs : Admissible s) (hL : 0 < L) :
    capped s L = (data s).XL s.cut.2 L :=
  (units s.counts hs.good _ _ (clock_times hs).2.1 s.list s.cut).2.2.2 L hL

end TetrominoDeposition.Sh.Upright.Windows
