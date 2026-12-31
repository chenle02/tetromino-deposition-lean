/-
Le Chen. L:mix-n-g02: the launches between two launch times, on
the time-ordered list of the stream launches of a box, and what they add to the enlarged word.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearTieWords
public import TetrominoDeposition.Cell.IncrementPricesDelete

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

open Graphical
open Cell Cell.Competition

namespace NearTie

open scoped Classical

variable {x : ClockField} {t : Time} {Λ : Finset ℤ} {U V₁ V₂ : List SKey} {w₀ w₁ w : SKey}
  {c k : ℤ}

/-- Each stream is monotone, and its launches are read by its counts. -/
def readable (x : ClockField) (t : Time) : Prop :=
  (∀ p, Monotone (x p)) ∧ ∀ w : SKey, w.2 < x w.1 t → ∀ v, tstamp x t w ≤ v ↔ w.2 < x w.1 v

/-- The launches strictly between the times of w₁ and w₀. -/
lemma between (hx : readable x t) (h : listed x Λ t (U ++ w₀ :: (V₁ ++ w₁ :: V₂))) :
    w ∈ V₁ ↔ w.1.1 ∈ Λ ∧ x w.1 (tstamp x t w₁) ≤ w.2 ∧ w.2 < x w.1 (tstamp x t w₀) ∧ w ≠ w₀ := by
  have h1 := List.pairwise_append.1 h.2
  have h2 := List.pairwise_cons.1 h1.2.1
  have h3 := List.pairwise_append.1 h2.2
  have h4 := List.pairwise_cons.1 h3.2.1
  constructor
  · intro hw
    obtain ⟨g1,g2⟩ := (h.1 w).1 (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ hw)))
    have a1 := h2.1 w (List.mem_append_left _ hw)
    refine ⟨g1,not_lt.mp fun hh => ?_,(hx.2 w g2 _).1 a1.le,fun e => ?_⟩
    · exact ((hx.2 w g2 _).2 hh).not_gt (h3.2.2 w hw w₁ List.mem_cons_self)
    · rw [e] at a1; exact lt_irrefl _ a1
  · rintro ⟨g1,g2,g3,g4⟩
    have g5 : w.2 < x w.1 t := g3.trans_le (hx.1 _ (arrival_horizon _ _ _ _))
    have a1 : tstamp x t w ≤ tstamp x t w₀ := (hx.2 w g5 _).2 g3
    have a2 : tstamp x t w₁ < tstamp x t w := not_le.mp fun hh => ((hx.2 w g5 _).1 hh).not_ge g2
    rcases List.mem_append.1 ((h.1 w).2 ⟨g1,g5⟩) with m|m
    · exact absurd a1 (not_le.mpr (h1.2.2 w m w₀ List.mem_cons_self))
    rcases List.mem_append.1 ((List.mem_cons.1 m).resolve_left g4) with m|m
    · exact m
    rcases List.mem_cons.1 m with e|m
    · exact absurd a2 (by rw [e]; exact lt_irrefl _)
    · exact absurd a2 (h4.1 w m).not_gt

/-- How many launches of the stream p there are. -/
def tally (p : Tag) (V : List SKey) : ℕ := (V.filter fun w => decide (w.1 = p)).length

/-- It is the step of the count of p. -/
lemma tally_between (hx : readable x t) (h : listed x Λ t (U ++ w₀ :: (V₁ ++ w₁ :: V₂))) {p : Tag}
    (hp : p.1 ∈ Λ) (h0 : p ≠ w₀.1) :
    tally p V₁ = x p (tstamp x t w₀) - x p (tstamp x t w₁) := by
  have h1 := (List.pairwise_append.1 h.2).2.1
  have h2 := (List.pairwise_append.1 (List.pairwise_cons.1 h1).2).1
  have hn : ((V₁.filter fun w => decide (w.1 = p)).map Prod.snd).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine (h2.filter _).imp_of_mem fun {a b} ha hb hab e => ?_
    have a1 := of_decide_eq_true (List.mem_filter.1 ha).2
    have b1 := of_decide_eq_true (List.mem_filter.1 hb).2
    rw [Prod.ext (a1.trans b1.symm) e] at hab
    exact lt_irrefl _ hab
  have e : ((V₁.filter fun w => decide (w.1 = p)).map Prod.snd).toFinset =
      Finset.Ico (x p (tstamp x t w₁)) (x p (tstamp x t w₀)) := by
    ext j
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
      Finset.mem_Ico]
    constructor
    · rintro ⟨w,⟨m,rfl⟩,rfl⟩
      obtain ⟨-,g2,g3,-⟩ := (between hx h).1 m
      exact ⟨g2,g3⟩
    · rintro ⟨g2,g3⟩
      exact ⟨(p,j),⟨(between hx h).2 ⟨hp,g2,g3,fun e => h0 (congrArg Prod.fst e)⟩,rfl⟩,rfl⟩
  rw [tally, ← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup hn, e, Nat.card_Ico]

/-- A stream launch in the word with the extra row c. -/
def tagged (c : ℤ) (w : SKey) : Launch := (if w.1.1 < c then some w.1.1 else none,w.1.2)

lemma tally_cons (p : Tag) (w : SKey) (V : List SKey) :
    (tally p (w::V) : ℝ) = (if w.1 = p then 1 else 0) + tally p V := by
  unfold tally
  by_cases hp : w.1 = p
  · rw [List.filter_cons_of_pos (by simpa using hp), ite_eq_left hp, List.length_cons]
    push_cast; ring
  · rw [List.filter_cons_of_neg (by simpa using hp), ite_eq_right hp, zero_add]

/-- A site outside the box carries no ordinary launch. -/
lemma excess_edge (hk : c ≤ k) (V : List SKey) :
    (tally (c,true) V : ℝ) + tally (c,false) V ≤ excess k (V.map (tagged c)) := by
  induction V with
  | nil => simp [tally, excess]
  | cons w V ih =>
    obtain ⟨⟨i,e⟩,j⟩ := w
    rw [List.map_cons, excess_cons]
    simp only [tally_cons, tagged, Prod.mk.injEq]
    by_cases h1 : i < c
    · have h2 : i ≠ c := h1.ne
      have h3 : i ≠ k := by omega
      simp [h1, h2, h3]; linarith
    · by_cases h2 : i = c
      · subst h2
        cases e <;> simp <;> linarith
      · simp [h1, h2]; linarith

/-- The extra launches less those of the site k. -/
lemma excess_ge (hk : k < c) (V : List SKey) :
    (tally (c,true) V : ℝ) + tally (c,false) V - tally (k,true) V - tally (k,false) V ≤
      excess k (V.map (tagged c)) := by
  induction V with
  | nil => simp [tally, excess]
  | cons w V ih =>
    obtain ⟨⟨i,e⟩,j⟩ := w
    rw [List.map_cons, excess_cons]
    simp only [tally_cons, tagged, Prod.mk.injEq]
    by_cases h1 : i < c
    · have h2 : i ≠ c := h1.ne
      by_cases h3 : i = k
      · subst h3
        cases e <;> simp [h1, h2] <;> linarith
      · simp [h1, h2, h3]; linarith
    · have h3 : i ≠ k := fun h => h1 (h ▸ hk)
      by_cases h2 : i = c
      · subst h2
        cases e <;> simp [h3] <;> linarith
      · simp [h1, h2, h3]; linarith

/-- If no E launch of k is among them, only the S count of k is subtracted. -/
lemma tally_none (h : ∀ w ∈ V₁, w.1 ≠ (k,true)) : tally (k,true) V₁ = 0 := by
  rw [tally, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  exact fun w hw => by simpa using h w hw

end NearTie

end TetrominoDeposition.Mix
