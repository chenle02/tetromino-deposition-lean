/-
Le Chen. On the all-pairs event the outer prices are within a fixed window. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.OuterPrices.Target

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.OuterPrices

open Graphical

variable {M : ℕ} [NeZero M]

/-- A maximum of finite values over `WithBot` is the finite maximum. -/
lemma unbot_sup (q : ZMod M → ℝ) :
    (Finset.univ.sup fun z => ((q z : ℝ) : WithBot ℝ)).unbotD 0 =
      Finset.univ.sup' Finset.univ_nonempty q := by
  change WithBot.unbotD 0 (Finset.univ.sup (WithBot.some ∘ q)) = _
  rw [← Finset.coe_sup' Finset.univ_nonempty q, WithBot.unbotD_coe]

/-- The best score from the input prices g is within h ± E of the top price. -/
lemma enter_bounds {w : List (Letter M)} {h E : ℝ} (hw : Passages.allPairs w h E)
    (g : Surface M) (y : ZMod M) :
    peak g + h - E ≤ enter w g y ∧ enter w g y ≤ peak g + h + E := by
  choose k hk hb using fun z => hw y z
  have he : enter w g y = Finset.univ.sup' Finset.univ_nonempty (fun z => g z + k z) := by
    rw [← unbot_sup]
    unfold enter
    congr 1
    refine Finset.sup_congr rfl fun z _ => ?_
    rw [hk z, WithBot.map_coe, ← WithBot.coe_add]
  rw [he]
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  constructor
  · refine le_trans ?_ (Finset.le_sup' (fun z => g z + k z) (Finset.mem_univ z₀))
    have := (abs_le.mp (hb z₀)).1
    change peak g + h - E ≤ g z₀ + k z₀
    rw [peak, hz₀]
    linarith
  · refine Finset.sup'_le _ _ fun z _ => ?_
    have h1 : g z ≤ peak g := Finset.le_sup' g (Finset.mem_univ z)
    have := (abs_le.mp (hb z)).2
    linarith

/-- The best score to the output prices f is within h ± E of the top price. -/
lemma leave_bounds {w : List (Letter M)} {h E : ℝ} (hw : Passages.allPairs w h E)
    (f : Surface M) (x : ZMod M) :
    peak f + h - E ≤ leave w f x ∧ leave w f x ≤ peak f + h + E := by
  choose k hk hb using fun z => hw z x
  have he : leave w f x = Finset.univ.sup' Finset.univ_nonempty (fun z => k z + f z) := by
    rw [← unbot_sup]
    unfold leave
    congr 1
    refine Finset.sup_congr rfl fun z _ => ?_
    rw [hk z, WithBot.map_coe, ← WithBot.coe_add]
  rw [he]
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  constructor
  · refine le_trans ?_ (Finset.le_sup' (fun z => k z + f z) (Finset.mem_univ z₀))
    have := (abs_le.mp (hb z₀)).1
    change peak f + h - E ≤ k z₀ + f z₀
    rw [peak, hz₀]
    linarith
  · refine Finset.sup'_le _ _ fun z _ => ?_
    have h1 : f z ≤ peak f := Finset.le_sup' f (Finset.mem_univ z)
    have := (abs_le.mp (hb z)).2
    linarith

/-- The upper bound holds by the definition of `peak`. -/
lemma normalize_nonpos (F : Surface M) (x : ZMod M) : normalize F x ≤ 0 := by
  have : F x ≤ peak F := Finset.le_sup' F (Finset.mem_univ x)
  unfold normalize
  linarith

/-- Values in a window of width D lose at most D on normalization. -/
lemma normalize_lower {F : Surface M} {lo D : ℝ} (hlo : ∀ y, lo ≤ F y)
    (hhi : ∀ y, F y ≤ lo + D) (x : ZMod M) : -D ≤ normalize F x := by
  have hp : peak F ≤ lo + D := Finset.sup'_le _ _ fun y _ => hhi y
  have := hlo x
  unfold normalize
  linarith

/-- On the all-pairs event, both normalized price sets lie in [−2E, 0]. -/
lemma prices_window {w w' : List (Letter M)} {h E : ℝ} (hw : Passages.allPairs w h E)
    (hw' : Passages.allPairs w' h E) (f g : Surface M) (x : ZMod M) :
    -(2*E) ≤ normalize (enter w g) x ∧ normalize (enter w g) x ≤ 0 ∧
      -(2*E) ≤ normalize (leave w' f) x ∧ normalize (leave w' f) x ≤ 0 := by
  refine ⟨normalize_lower (lo := peak g + h - E) (fun y => (enter_bounds hw g y).1)
      (fun y => by linarith [(enter_bounds hw g y).2]) x, normalize_nonpos _ x,
    normalize_lower (lo := peak f + h - E) (fun y => (leave_bounds hw' f y).1)
      (fun y => by linarith [(leave_bounds hw' f y).2]) x, normalize_nonpos _ x⟩

end TetrominoDeposition.Ring.OuterPrices
