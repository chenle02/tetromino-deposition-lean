/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchGaps.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Used
public import TetrominoDeposition.Shells.PassageAgreement.Window

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.PassageAgreement

variable {X Y Z : AxisZ} {o : ZeroOption} {p : History} {Q : Set (ℝ × Tag)} {I : Fin 4 → Set ℝ}
  {t₀ t₁ : Fin 4 → ℝ}

/-- The first and the last used launch of each strip, as `uses_all` gives them. -/
structure Portion (Q : Set (ℝ × Tag)) (o : ZeroOption) (p : History) (I : Fin 4 → Set ℝ)
    (t₀ t₁ : Fin 4 → ℝ) : Prop where
  first : ∀ i, t₀ i ∈ I i
  last : ∀ i, t₁ i ∈ I i
  le : ∀ i, t₀ i ≤ t₁ i
  on₀ : ∀ i, p.On o (before (t₀ i))
  on₁ : ∀ i, p.On o (after (t₁ i))
  all : ∀ i, ∀ t ∈ I i, p.first ≤ before t → after t ≤ p.last → Used Q p t →
    t ∈ Icc (t₀ i) (t₁ i)

lemma Portion.lt (h : Portion Q o p I t₀ t₁) (hI : ∀ i j, i < j → ∀ t ∈ I i, ∀ u ∈ I j, t < u)
    (i j : Fin 4) (hij : i < j) : t₁ i < t₀ j := hI i j hij _ (h.last i) _ (h.first j)

/-- Every used launch of the path lies in one of the four portions. -/
lemma Portion.used (h : Portion Q o p I t₀ t₁) (hin : ∀ q ∈ Q, ∃ i, q.1 ∈ I i) {t : ℝ}
    (h1 : p.first ≤ before t) (h2 : after t ≤ p.last) (hu : Used Q p t) :
    ∃ i, t ∈ Icc (t₀ i) (t₁ i) := by
  obtain ⟨e,he⟩ := id hu
  obtain ⟨i,hi⟩ := hin _ he
  exact ⟨i,h.all i t hi h1 h2 hu⟩

/-- A piece between two consecutive portions sees the same launches in X and Y. -/
theorem Portion.gap (h : Portion Q o p I t₀ t₁)
    (hI : ∀ i j, i < j → ∀ t ∈ I i, ∀ u ∈ I j, t < u) (hin : ∀ q ∈ Q, ∃ i, q.1 ∈ I i)
    (hY : ∀ t z, Launch Y t z ↔ Launch X t z ∨ (t,z) ∈ Q) (i j : Fin 4) (hij : i.val+1 = j.val) :
    SeesSame Y X p (after (t₁ i)) (before (t₀ j)) := by
  refine sees_unused hY fun t h1 h2 hu => ?_
  obtain ⟨m,m0,m1⟩ := h.used hin ((h.on₁ i).2.1.trans h1) (h2.trans (h.on₀ j).2.2) hu
  have g1 := after_le_before.mp h1
  have g2 := after_le_before.mp h2
  rcases lt_trichotomy m i with hm | hm | hm
  · linarith [h.lt hI m i hm,h.le i]
  · subst hm; linarith
  · rcases (show j ≤ m from Fin.le_def.mpr (by have := Fin.lt_def.mp hm; omega)).eq_or_lt with e | e
    · subst e; linarith
    · linarith [h.lt hI j m e,h.le j]

/-- The prefix up to the first portion sees the launches of any Z that agrees with X there. -/
theorem Portion.before_all (h : Portion Q o p I t₀ t₁)
    (hI : ∀ i j, i < j → ∀ t ∈ I i, ∀ u ∈ I j, t < u) (hin : ∀ q ∈ Q, ∃ i, q.1 ∈ I i)
    (hY : ∀ t z, Launch Y t z ↔ Launch X t z ∨ (t,z) ∈ Q)
    (hZ : ∀ t < t₀ 0, ∀ z, Launch X t z ↔ Launch Z t z) :
    SeesSame Y Z p p.first (before (t₀ 0)) := by
  intro t h1 h2 e
  have g := after_le_before.mp h2
  refine Iff.trans (sees_unused hY (fun t h1 h2 hu => ?_) t h1 h2 e) (hZ t g _)
  obtain ⟨m,m0,-⟩ := h.used hin h1 (h2.trans (h.on₀ 0).2.2) hu
  have g := after_le_before.mp h2
  rcases (Fin.zero_le m).eq_or_lt with e | e
  · subst e; linarith
  · linarith [h.lt hI 0 m e,h.le 0]

/-- The suffix from the last portion on, in the same way. -/
theorem Portion.after_all (h : Portion Q o p I t₀ t₁)
    (hI : ∀ i j, i < j → ∀ t ∈ I i, ∀ u ∈ I j, t < u) (hin : ∀ q ∈ Q, ∃ i, q.1 ∈ I i)
    (hY : ∀ t z, Launch Y t z ↔ Launch X t z ∨ (t,z) ∈ Q)
    (hZ : ∀ t, t₁ 3 < t → ∀ z, Launch X t z ↔ Launch Z t z) :
    SeesSame Y Z p (after (t₁ 3)) p.last := by
  intro t h1 h2 e
  refine Iff.trans (sees_unused hY (fun t h1 h2 hu => ?_) t h1 h2 e)
    (hZ t (after_le_before.mp h1) _)
  obtain ⟨m,-,m1⟩ := h.used hin ((h.on₁ 3).2.1.trans h1) h2 hu
  have g := after_le_before.mp h1
  rcases (Fin.le_last m).eq_or_lt with e | e
  · subst e; exact absurd m1 (not_le.mpr g)
  · linarith [h.lt hI m 3 e,h.le 3]

end TetrominoDeposition.Sh.Upright.MatchPort
