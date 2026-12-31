/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WindowGainTarget
public import TetrominoDeposition.Cell.SortRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {X U W R S : List Launch} {A D V H : List Letter} {z : Letter}
  {p q : ℤ → Bool} {j y k : ℤ} {u b : ℝ} {m : ℕ}

/-- Intersection of all separated choices containing j. -/
def leastRows (H : List Letter) (j : ℤ) : ℤ → Bool := by
  classical
  exact fun i => decide (∀ p : ℤ → Bool, p j = true → separatedRows p H → p i = true)

lemma in_least {i : ℤ} : leastRows H j i = true ↔
    ∀ p : ℤ → Bool, p j = true → separatedRows p H → p i = true := by
  classical
  exact decide_eq_true_iff

lemma least_self (H : List Letter) (j : ℤ) : leastRows H j j = true :=
  in_least.mpr fun _ h _ => h

lemma least_sep (H : List Letter) (j : ℤ) : separatedRows (leastRows H j) H := by
  intro z hz w hw h
  by_contra hn
  have e : ∀ p, separatedRows p H → p z.1 = p w.1 :=
    fun p hp => by_contradiction fun he => hn (hp z hz w hw he)
  apply h
  apply Bool.eq_iff_iff.mpr
  rw [in_least,in_least]
  exact ⟨fun g p a s => e p s ▸ g p a s,fun g p a s => (e p s).symm ▸ g p a s⟩

lemma least_same {K : List Letter} (e : ∀ z, z ∈ H ↔ z ∈ K) (j : ℤ) :
    leastRows H j = leastRows K j := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [in_least,in_least]
  exact ⟨fun g p a s => g p a (s.sub fun z hz => (e z).mp hz),
    fun g p a s => g p a (s.sub fun z hz => (e z).mpr hz)⟩

lemma rows_size (h : ∀ i, p i = true → q i = true) (H : List Letter) :
    (rows p H).length ≤ (rows q H).length := by
  induction H with
  | nil => exact le_rfl
  | cons z H ih =>
    cases e : p z.1 with
    | true => simpa [rows,e,h _ e] using ih
    | false =>
      cases f : q z.1 <;> simp [rows,e,f] at ih ⊢ <;> omega

lemma rows_union (p : ℤ → Bool) (H : List Letter) (z : Letter) :
    z ∈ rows p H ++ rows (opposite p) H ↔ z ∈ H := by
  cases e : p z.1 <;> simp [rows,opposite,e]

end Competition

end TetrominoDeposition.Cell
