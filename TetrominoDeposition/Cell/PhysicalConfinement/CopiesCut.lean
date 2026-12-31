/-
Le Chen. Translation of both faces of a cut using the same route word. Book, Chapter 16
(E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Interface

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

/-- Translate every route by the same physical delay and integer shift. -/
def Moves (X Y : Counts × Marks) (a : Time) (k : ℤ) : Prop :=
  ∀ (s t : Time), s ≤ t → ∀ (x y q : ℤ) (cs : List ℤ),
    Route X.1 X.2 s y (Ioc s t) cs x q ↔
    Route Y.1 Y.2 (a+s) (y+k) (Ioc (a+s) (a+t)) cs (x+k) q

variable {X Y : Counts × Marks} {a t r : Time} {k x y q p : ℤ} {cs : List ℤ}

lemma Moves.window (h : Moves X Y a k) (t : Time) (x y q : ℤ) (cs : List ℤ) :
    Route X.1 X.2 0 y (Ioc 0 t) cs x q ↔
    Route Y.1 Y.2 a (y+k) (Ioc a (a+t)) cs (x+k) q := by
  simpa only [add_zero] using h 0 t bot_le x y q cs

lemma Moves.ordinary (h : Moves X Y a k) (hr : r ≤ t) :
    modOrdCut X.1 X.2 0 t cs x y q r p ↔
    modOrdCut Y.1 Y.2 a (a+t) cs (x+k) (y+k) q (a+r) (p+k) := by
  unfold modOrdCut
  simp only [h r t hr, h.window]

/-- A left neighbourhood of the physical cut stays on the same side of
the cut under a restart. At the left endpoint use the ordinary split. -/
lemma Moves.cut (h : Moves X Y a k) (hr : r ≤ t) (e : Bool) :
    modCutPos X.1 X.2 0 t cs x y q r e p ↔
    modCutPos Y.1 Y.2 a (a+t) cs (x+k) (y+k) q (a+r) e (p+k) := by
  cases e
  · exact h.ordinary hr
  simp only [modCutPos, h.ordinary hr, add_eq_left]
  apply or_congr_right
  constructor
  · rintro ⟨r₀,_,hr₀,h₀⟩
    refine ⟨a + r₀, le_self_add, add_lt_add_right hr₀ _, ?_⟩
    intro R hR hRr haR
    obtain ⟨r',rfl⟩ := exists_add_of_le haR
    have h' := (add_lt_add_iff_left a).mp hRr
    exact (h.ordinary (h'.le.trans hr)).mp
      (h₀ r' ((add_le_add_iff_left a).mp hR) h' bot_le)
  rintro ⟨R,hR,hr₀,h₀⟩
  obtain ⟨r₀,rfl⟩ := exists_add_of_le hR
  refine ⟨r₀,bot_le,(add_lt_add_iff_left a).mp hr₀,?_⟩
  intro r' h₁ h₂ _
  exact (h.ordinary (h₂.le.trans hr)).mpr
    (h₀ (a+r') (add_le_add_right h₁ _) (add_lt_add_right h₂ _) le_self_add)

end TetrominoDeposition.Cell.PhysicalConfinement
