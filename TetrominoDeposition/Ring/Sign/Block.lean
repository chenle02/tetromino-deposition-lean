/-
Le Chen. A block of 10L+1 prescribed launches gains one unit. For T:ring-sign, Step 4: Book,
Chapter 13.
-/
module

public import TetrominoDeposition.Ring.Sign.Process

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Ring.Sign

open Graphical

variable {L : ℕ}

/-- An interacting mark sends the score at its anchor one site to the right. -/
lemma send_right : ∀ g : Mark, Cell.interacting g →
    0 ∈ footprint g ∧ 1 ∈ readers g ∧ 0 ≤ weight g 0 1 := by
  unfold Cell.interacting
  decide

lemma anchor_covered : ∀ g : Mark, 0 ∈ footprint g := by decide

lemma pull_send (ξ : ZMod L → ℤ) {g : Mark} (hg : Cell.interacting g) (y : ZMod L) :
    ξ y ≤ pullBack ξ (y, g) (y + 1) := by
  obtain ⟨h₀, h₁, hw⟩ := send_right g hg
  have := pull_offer ξ (a := (y, g)) h₀ h₁
  simp only [Int.cast_zero, add_zero, Int.cast_one] at this
  omega

lemma pull_stay (ξ : ZMod L → ℤ) (g : Mark) (y : ZMod L) :
    ξ y + 1 ≤ pullBack ξ (y, g) y := by
  have h₀ := anchor_covered g
  obtain ⟨hr, hw, _⟩ := step_bounds g 0 h₀
  have := pull_offer ξ (a := (y, g)) h₀ hr
  simp only [Int.cast_zero, add_zero] at this
  omega

lemma pull_four {η : ZMod L → ℤ} {t : ℤ} (h : ∀ y, η y ≤ t) (a : Letter L) (z : ZMod L) :
    pullBack η a z ≤ t + 4 := by
  refine pull_le.mpr ⟨by have := h z; omega, fun j hj c hc _ => ?_⟩
  have h₁ := ((step_bounds a.2 j hj).2.2 c hc).2.2
  have h₂ := h (a.1 + j)
  omega

variable [NeZero L]

omit [NeZero L] in
lemma move_four {s : State L} {t : ℤ} (h : ∀ y, s.1 y ≤ t) (x : Tick L) (y : ZMod L) :
    (move s x).1 y ≤ t + 4 := by
  unfold move
  split_ifs
  · have := h y
    simp only
    omega
  · exact pull_four h _ y

omit [NeZero L] in
/-- L launches of g, each one site farther right, bring one score to all sites. -/
lemma sweep {s : ℕ → State L} {x : ℕ → Tick L} (hs : ∀ i, s (i+1) = move (s i) (x i)) {g : Mark}
    (hg : Cell.interacting g) {J : ℕ} {y₀ : ZMod (L+1)}
    (hx : ∀ i < L, common (s (J+i)) (x (J+i)) = (y₀ + i, g)) {t V : ℤ}
    (hη : ∀ y, (s J).1 y ≤ t) (hξ : V ≤ (s J).2.1 y₀) :
    (∀ y, (s (J+L)).1 y ≤ t + 4 * L) ∧ ∀ z, V ≤ (s (J+L)).2.1 z := by
  have h : ∀ i ≤ L, (∀ y, (s (J+i)).1 y ≤ t + 4 * i) ∧
      ∀ j ≤ i, V ≤ (s (J+i)).2.1 (y₀ + j) := by
    intro i
    induction i with
    | zero =>
      refine fun _ => ⟨by simpa using hη, fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      simpa using hξ
    | succ i ih =>
      intro hi
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      rw [← add_assoc, hs]
      refine ⟨fun y => ?_, fun j hj => ?_⟩
      · have := move_four h₁ (x (J+i)) y
        push_cast
        omega
      · rw [move_large, hx i (by omega)]
        rcases Nat.le_succ_iff.mp hj with hj | rfl
        · exact (h₂ j hj).trans (pull_keep _ _ _)
        · have := (h₂ i le_rfl).trans (pull_send _ hg _)
          push_cast
          rwa [← add_assoc]
  obtain ⟨h₁, h₂⟩ := h L le_rfl
  refine ⟨h₁, fun z => ?_⟩
  have := h₂ (z - y₀).val (by have := ZMod.val_lt (z - y₀); omega)
  simpa using this

/-- While the larger ring alone launches at the threshold, nothing else changes. -/
lemma pile {s : ℕ → State L} {x : ℕ → Tick L} (hs : ∀ i, s (i+1) = move (s i) (x i)) {g : Mark}
    {J n : ℕ} (hx : ∀ i < n, common (s (J+i)) (x (J+i)) =
      ((turn (s (J+i)).1 (s (J+i)).2.2 g : ZMod (L+1)), g)) :
    ∀ i ≤ n, (s (J+i)).1 = (s J).1 ∧ (s (J+i)).2.2 = (s J).2.2 ∧
      (s J).2.1 (turn (s J).1 (s J).2.2 g) + i ≤ (s (J+i)).2.1 (turn (s J).1 (s J).2.2 g) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
    have e := hx i (by omega)
    have hg : (x (J+i)).2.2 = g := congrArg Prod.snd e
    have hu : (x (J+i)).1 = Fin.last L := by
      have := congrArg Prod.fst e
      simp only [common, hg] at this
      exact spot_turn.mp this
    rw [← add_assoc, hs]
    refine ⟨by simp [move, hu, h₁], by simp [move, hu, h₂], ?_⟩
    rw [move_large, e, h₁, h₂]
    have := pull_stay (s (J+i)).2.1 g (turn (s J).1 (s J).2.2 g)
    push_cast
    omega

/-- **One block gains a unit.** At its end every score of the larger ring exceeds every
score of the smaller one by the old gain plus one. -/
theorem block_gain {s : ℕ → State L} {x : ℕ → Tick L} (hs : ∀ i, s (i+1) = move (s i) (x i))
    {g : Mark} (hg : Cell.interacting g) {J : ℕ} {b : ℤ} (h : Holds (s J) b)
    {y₀ : ZMod (L+1)} (hy : ∀ z, (s J).2.1 z ≤ (s J).2.1 y₀)
    (h₁ : ∀ i < L, common (s (J+i)) (x (J+i)) = (y₀ + i, g))
    (h₂ : ∀ i < 8*L+1, common (s (J+L+i)) (x (J+L+i)) =
      ((turn (s (J+L+i)).1 (s (J+L+i)).2.2 g : ZMod (L+1)), g))
    (h₃ : ∀ i < L, common (s (J+L+(8*L+1)+i)) (x (J+L+(8*L+1)+i)) =
      ((turn (s (J+L+(8*L+1))).1 (s (J+L+(8*L+1))).2.2 g : ZMod (L+1)) + i, g)) :
    Holds (s (J+(10*L+1))) (b+1) := by
  let V := (s J).2.1 y₀
  have hη : ∀ y, (s J).1 y ≤ V - b := by
    intro y
    have hl := lift_mem ((s J).2.2 + 1) y
    have := h (lift ((s J).2.2 + 1) y) (by omega) (by omega)
    rw [lift_cast] at this
    have := hy (lift ((s J).2.2 + 1) y)
    unfold V
    omega
  obtain ⟨a₁, a₂⟩ := sweep hs hg h₁ hη le_rfl
  obtain ⟨b₁, b₂, b₃⟩ := pile hs h₂ (8*L+1) le_rfl
  rw [← b₁, ← b₂] at b₃
  have a₃ := a₂ (turn (s (J+L+(8*L+1))).1 (s (J+L+(8*L+1))).2.2 g)
  obtain ⟨c₁, c₂⟩ := sweep hs hg h₃ (t := V - b + 4 * L) (V := V + (8*L+1))
    (by rw [b₁]; exact a₁) (by push_cast at b₃; omega)
  have e : J + (10*L+1) = J+L+(8*L+1)+L := by ring
  rw [e]
  intro z _ _
  have h₄ := c₁ z
  have h₅ := c₂ z
  omega

end TetrominoDeposition.Ring.Sign
