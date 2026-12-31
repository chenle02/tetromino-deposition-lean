/-
Le Chen. The edge chord, module 10 (paired flat winners), part 1: the two tie rules. The
leftmost and the rightmost maximizing start into a site over a window, as measurable functions
of the window film. Book, Chapter 14.

The coin of the book chooses between these two rules; here the coin word is fixed and the fair
coin is a deterministic average over words.
-/
module

public import TetrominoDeposition.Cell.Edge.Age

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### The least element of a bounded set of integers, measurably -/

section Lowest

open Classical

variable {X : Type*}

/-- −k is a lower bound of {x | p G x}, or the set has no lower bound of this form. -/
def lowP (p : X → ℤ → Prop) (G : X) (k : ℕ) : Prop :=
  (∀ x, p G x → -(k : ℤ) ≤ x) ∨ ¬ ∃ k' : ℕ, ∀ x, p G x → -(k' : ℤ) ≤ x

lemma lowP_exists (p : X → ℤ → Prop) (G : X) : ∃ k, lowP p G k := by
  by_cases h : ∃ k' : ℕ, ∀ x, p G x → -(k' : ℤ) ≤ x
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, Or.inl hk⟩
  · exact ⟨0, Or.inr h⟩

/-- The least admissible lower bound. -/
def lowK (p : X → ℤ → Prop) (G : X) : ℕ := Nat.find (lowP_exists p G)

/-- The candidate −lowK + i is in the set, or the set has no element above −lowK. -/
def lowI (p : X → ℤ → Prop) (G : X) (i : ℕ) : Prop :=
  p G (-(lowK p G : ℤ) + i) ∨ ¬ ∃ x, p G x ∧ -(lowK p G : ℤ) ≤ x

lemma lowI_exists (p : X → ℤ → Prop) (G : X) : ∃ i, lowI p G i := by
  by_cases h : ∃ x, p G x ∧ -(lowK p G : ℤ) ≤ x
  · obtain ⟨x, hx, hle⟩ := h
    refine ⟨(x + lowK p G).toNat, Or.inl ?_⟩
    rwa [show -(lowK p G : ℤ) + (((x + lowK p G).toNat : ℕ) : ℤ) = x by omega]
  · exact ⟨0, Or.inr h⟩

/-- The least element of {x | p G x} when it is nonempty and bounded below. -/
def lowest (p : X → ℤ → Prop) (G : X) : ℤ := -(lowK p G : ℤ) + Nat.find (lowI_exists p G)

/-- The greatest element of {x | p G x} when it is nonempty and bounded above. -/
def highest (p : X → ℤ → Prop) (G : X) : ℤ := -lowest (fun G x => p G (-x)) G

lemma lowest_spec {p : X → ℤ → Prop} {G : X} (hne : ∃ x, p G x)
    (hb : ∃ k : ℕ, ∀ x, p G x → -(k : ℤ) ≤ x) :
    p G (lowest p G) ∧ ∀ x, p G x → lowest p G ≤ x := by
  have hK : ∀ x, p G x → -(lowK p G : ℤ) ≤ x := by
    rcases Nat.find_spec (lowP_exists p G) with h | h
    · exact h
    · exact absurd hb h
  obtain ⟨x₀, hx₀⟩ := hne
  have hex : ∃ x, p G x ∧ -(lowK p G : ℤ) ≤ x := ⟨x₀, hx₀, hK x₀ hx₀⟩
  refine ⟨?_, fun x hx => ?_⟩
  · rcases Nat.find_spec (lowI_exists p G) with h | h
    · exact h
    · exact absurd hex h
  · have hi : lowI p G (x + lowK p G).toNat := by
      left
      rwa [show -(lowK p G : ℤ) + (((x + lowK p G).toNat : ℕ) : ℤ) = x by
        have := hK x hx; omega]
    have hm := Nat.find_min' (lowI_exists p G) hi
    have hx' := hK x hx
    unfold lowest
    omega

lemma highest_spec {p : X → ℤ → Prop} {G : X} (hne : ∃ x, p G x)
    (hb : ∃ k : ℕ, ∀ x, p G x → x ≤ k) :
    p G (highest p G) ∧ ∀ x, p G x → x ≤ highest p G := by
  have h := lowest_spec (p := fun G x => p G (-x)) (G := G)
    (by obtain ⟨x, hx⟩ := hne; exact ⟨-x, by simpa using hx⟩)
    (by
      obtain ⟨k, hk⟩ := hb
      exact ⟨k, fun x hx => by have := hk _ hx; omega⟩)
  refine ⟨h.1, fun x hx => ?_⟩
  have := h.2 (-x) (by simpa using hx)
  unfold highest
  omega

variable [MeasurableSpace X] {p : X → ℤ → Prop}

lemma lowK_meas (hp : ∀ x, Measurable fun G => p G x) : Measurable (lowK p) := by
  refine measurable_find (lowP_exists p) fun k => measurableSet_setOfPred.mpr ?_
  have hb : ∀ k' : ℕ, Measurable fun G => ∀ x, p G x → -(k' : ℤ) ≤ x :=
    fun k' => Measurable.forall fun x => (hp x).imp measurable_const
  exact (hb k).or (Measurable.exists hb).not

lemma lowest_meas (hp : ∀ x, Measurable fun G => p G x) : Measurable (lowest p) := by
  have hK := lowK_meas hp
  have hKz : Measurable fun G => -(lowK p G : ℤ) :=
    (measurable_of_countable fun k : ℕ => -(k : ℤ)).comp hK
  have hI : Measurable fun G => Nat.find (lowI_exists p G) := by
    refine measurable_find (lowI_exists p) fun i => ?_
    have h1 : MeasurableSet {G | p G (-(lowK p G : ℤ) + i)} :=
      meas_dep_set (K := fun G => -(lowK p G : ℤ) + i)
        ((measurable_of_countable fun k : ℕ => -(k : ℤ) + i).comp hK)
        (S := fun x => {G | p G x}) fun x => measurableSet_setOfPred.mpr (hp x)
    have h2 : MeasurableSet {G | ∃ x, p G x ∧ -(lowK p G : ℤ) ≤ x} :=
      measurableSet_setOfPred.mpr (Measurable.exists fun x => (hp x).and
        (measurableSet_setOfPred.mp (hKz (measurableSet_Iic : MeasurableSet (Set.Iic x)))))
    exact h1.union h2.compl
  exact (measurable_of_countable fun z : ℤ × ℕ => z.1 + (z.2 : ℤ)).comp (hKz.prodMk hI)

lemma highest_meas (hp : ∀ x, Measurable fun G => p G x) : Measurable (highest p) :=
  (lowest_meas (p := fun G x => p G (-x)) fun x => hp (-x)).neg

end Lowest

/-! ### Maximizing starts into a site, and the two tie rules -/

section Rules

/-- x is a maximizing start into a over a window film G of duration l. -/
def isWin (l : Time) (a : ℤ) (G : Film) (x : ℤ) : Prop :=
  ∃ q : ℤ, probe (initialWindow l) x a q (tape G) ∧
    ∀ x' q' : ℤ, probe (initialWindow l) x' a q' (tape G) → q' ≤ q

lemma isWin_meas (l : Time) (a x : ℤ) : Measurable fun G => isWin l a G x := by
  unfold isWin
  refine Measurable.exists fun q => ?_
  refine (pr_meas' l x a q).and (Measurable.forall fun x' => Measurable.forall fun q' =>
    (pr_meas' l x' a q').imp measurable_const)
where
  pr_meas' (l : Time) (x a q : ℤ) :
      Measurable fun G : Film => probe (initialWindow l) x a q (tape G) :=
    measurableSet_setOfPred.mp (probe_film_meas _ x a q)

/-- The tie rule of a coin value: the leftmost maximizing start for `false`, the rightmost for
`true`. -/
def tsel (c : Bool) (l : Time) (G : Film) (a : ℤ) : ℤ :=
  if c then highest (isWin l a) G else lowest (isWin l a) G

lemma tsel_meas (c : Bool) (l : Time) (a : ℤ) : Measurable fun G => tsel c l G a := by
  cases c
  · exact lowest_meas (isWin_meas l a)
  · exact highest_meas (isWin_meas l a)

/-- The flat reward into a over a window film G of duration l. -/
def fr (l : Time) (G : Film) (a : ℤ) : ℝ := pathTop l G a

lemma fr_meas (l : Time) (a : ℤ) : Measurable fun G => fr l G a := pathTop_meas l a

variable {g : Film}

/-- On a ready film, a maximizing start of the window is a start whose exact passage weight is
the largest over all starts. -/
lemma isWin_iff (hg : readyFilm g) (l : Time) (a x : ℤ) :
    isWin l a (early l g) x ↔ ∃ q : ℤ, passage (frames g) g.val.2 0 l x a = ↑q ∧
      ∀ x' q' : ℤ, passage (frames g) g.val.2 0 l x' a = ↑q' → q' ≤ q := by
  have hiff := fun x q => probe_early_iff hg l x a q
  constructor
  · rintro ⟨q, h1, h2⟩
    refine ⟨q, exact_of (hiff x) h1 fun q' h => h2 x q' h, fun x' q' h => ?_⟩
    exact h2 x' q' ((hiff x' q').mpr (le_of_eq h.symm))
  · rintro ⟨q, h1, h2⟩
    refine ⟨q, (hiff x q).mpr (le_of_eq h1.symm), fun x' q' h => ?_⟩
    have h' := (hiff x' q').mp h
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h'))
    rw [← hv, WithBot.coe_le_coe] at h'
    exact h'.trans (h2 x' v hv.symm)

/-- On a ready film the window has a maximizing start into every site, and its weight is the
flat reward. -/
lemma win_exists_at (hg : readyFilm g) (l : Time) (a : ℤ) :
    ∃ x q : ℤ, passage (frames g) g.val.2 0 l x a = ↑q ∧ (q : ℝ) = fr l (early l g) a ∧
      isWin l a (early l g) x := by
  obtain ⟨⟨x, q, hq, hL⟩, hall⟩ := line_top hg.1 hg.2 g.val.2 l a
  have hfr : fr l (early l g) a = lineScore (frames g) g.val.2 a (initialWindow l) .output 0 :=
    pathTop_early hg l a
  refine ⟨x, q, hq, by rw [hfr, hL], (isWin_iff hg l a x).mpr ⟨q, hq, fun x' q' h => ?_⟩⟩
  have h3 := hall x' q' h
  rw [← hL] at h3
  exact_mod_cast h3

/-- A maximizing start lies in the reach interval of the output. -/
lemma isWin_reach (hg : readyFilm g) {l : Time} {a x : ℤ} (hw : isWin l a (early l g) x) :
    a - outward false (frames g) (flags g) 0 l a ≤ x ∧
      x ≤ a + outward true (frames g) (flags g) 0 l a := by
  obtain ⟨q, hq, -⟩ := (isWin_iff hg l a x).mp hw
  have hne : canReach (frames g) (flags g) 0 l x a := by
    rw [canReach, ← flags_marks g, hq]; exact WithBot.coe_ne_bot
  exact (reach_interval hg.1 (zero_le (a := l))).mp hne

/-- The weight of a maximizing start is the flat reward. -/
lemma isWin_fr (hg : readyFilm g) {l : Time} {a x : ℤ} (hw : isWin l a (early l g) x) :
    ∃ q : ℤ, passage (frames g) g.val.2 0 l x a = ↑q ∧ (q : ℝ) = fr l (early l g) a ∧
      ∀ x' q' : ℤ, passage (frames g) g.val.2 0 l x' a = ↑q' → q' ≤ q := by
  obtain ⟨q, hq, hmax⟩ := (isWin_iff hg l a x).mp hw
  obtain ⟨x₀, q₀, hq₀, hfr₀, -⟩ := win_exists_at hg l a
  obtain ⟨-, hall⟩ := line_top hg.1 hg.2 g.val.2 l a
  have hfr : fr l (early l g) a = lineScore (frames g) g.val.2 a (initialWindow l) .output 0 :=
    pathTop_early hg l a
  refine ⟨q, hq, le_antisymm ?_ ?_, hmax⟩
  · rw [hfr]; exact hall x q hq
  · rw [← hfr₀]; exact_mod_cast hmax x₀ q₀ hq₀

/-- The two tie rules on a ready film: the chosen start is a maximizing start, it is the least
one for `false` and the greatest one for `true`, and it lies in the reach interval. -/
theorem tsel_spec (hg : readyFilm g) (c : Bool) (l : Time) (a : ℤ) :
    isWin l a (early l g) (tsel c l (early l g) a) ∧
      ∀ x, isWin l a (early l g) x →
        (if c then x ≤ tsel c l (early l g) a else tsel c l (early l g) a ≤ x) := by
  have hne : ∃ x, isWin l a (early l g) x := by
    obtain ⟨x, -, -, -, hx⟩ := win_exists_at hg l a
    exact ⟨x, hx⟩
  cases c
  · have hb : ∃ k : ℕ, ∀ x, isWin l a (early l g) x → -(k : ℤ) ≤ x :=
      ⟨outward false (frames g) (flags g) 0 l a + a.natAbs, fun x hx => by
        have := (isWin_reach hg hx).1; have := neg_abs_le a; push_cast; omega⟩
    exact lowest_spec hne hb
  · have hb : ∃ k : ℕ, ∀ x, isWin l a (early l g) x → x ≤ k :=
      ⟨outward true (frames g) (flags g) 0 l a + a.natAbs, fun x hx => by
        have := (isWin_reach hg hx).2; have := le_abs_self a; push_cast; omega⟩
    exact highest_spec hne hb

end Rules

end TetrominoDeposition.Cell.Edge
