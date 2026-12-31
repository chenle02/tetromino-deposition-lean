/-
Le Chen. A local exceptional test for a single grid query. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionSearch

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

open Competition Ring.Confined

variable {A : Tag → Set Time} {a b : Time} {x y : ℤ} {k : ℕ} {u : ℝ}
  {n : Counts} {M : Bits}

def around (y : ℤ) (k : ℕ) : Finset ℤ := Finset.Icc (y - 4*k) (y + 4*k)

def problem (x y : ℤ) (k : ℕ) (u : ℝ) (l : List Letter) : Prop :=
  deep k y l ∨ l.foldr readRow (startPay k x u) y < u

def testAt (A : Tag → Set Time) (a b : Time) (x y : ℤ) (k : ℕ) (u : ℝ) : Set ClockField :=
  {f | problem x y k u (boxLetters a b (around y k) (region A f))}

lemma test_local : IsLocal A (testAt A a b x y k u) :=
  words_local A a b (around y k) a b (around y k) (fun l _ => problem x y k u l)

def readsWindow (A : Tag → Set Time) (a b : Time) (y : ℤ) (k : ℕ) : Prop :=
  ∀ p : Tag, p.1 ∈ around y k → Ioc a b ⊆ A p

/-- On regular good clocks the word of the local window reads the two
tests exactly. Only evaluate the unrestricted score in the shallow case. -/
lemma test_iff (hn : good n) (hab : a ≤ b) (hw : readsWindow A a b y k) :
    fieldOf n M ∈ testAt A a b x y k u ↔ chain n a k y (Ioc a b) ∨
      flow realStep n (marks M) a (startPay k x u) b y < u := by
  obtain ⟨l, hl, _⟩ := schedule_exists hn.1 a b (around y k)
  change problem _ _ _ _ _ ↔ _
  rw [word_read hn.1 M hab hw hl, problem, ← depth_word hn.1 M hl (i := y) (k := k) (fun _ h => h)]
  by_cases hd : chain n a k y (Ioc a b)
  · exact iff_of_true (.inl hd) (.inl hd)
  · rw [flow_word hn hab M hl (fun _ h => h) hd]

lemma test_off (hn : good n) (hab : a ≤ b) (hw : readsWindow A a b y k)
    (h : fieldOf n M ∉ testAt A a b x y k u) :
    ∃ q V, traceLine n M a (Ioc a b) y x q V ∧
      (∀ z ∈ V, |(z : ℝ) - y| ≤ k) ∧ u ≤ q := by
  rw [test_iff hn hab hw] at h
  exact trace_of_score hn (fun e => h (.inl e)) (le_of_not_gt fun e => h (.inr e))

lemma test_on (hn : good n) (hab : a ≤ b) (hw : readsWindow A a b y k)
    (h : fieldOf n M ∈ testAt A a b x y k u) :
    chain n a k y (Ioc a b) ∨ ¬ earns n M a b x y u := by
  exact ((test_iff hn hab hw).mp h).imp_right fun e hr => e.not_ge (score_of_route hn hr k)

end TetrominoDeposition.Cell.PowerConnection
