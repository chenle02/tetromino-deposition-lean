/-
Le Chen. L:word-projection. Equal weights after translating and interleaving. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjection.Interleave
public import TetrominoDeposition.FiniteRing.WordProjection.Witness
public import TetrominoDeposition.FiniteRing.WordProjection.Commute

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Test

open MeasureTheory ProbabilityTheory Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
    {fast slow : List (Letter L)} {S P : Finset (ZMod L)}

def hit (w : List (Letter L)) (P : Finset (ZMod L)) (z : ZMod L)
    (b : List (Letter L)) : ℝ :=
  if b.filter (inRegion P z) = w.map (turn z) then 1 else 0

def sign (fast slow : List (Letter L)) (P : Finset (ZMod L)) (z : ZMod L)
    (b : List (Letter L)) : ℝ := hit fast P z b - hit slow P z b

def totalSign (fast slow : List (Letter L)) (P : Finset (ZMod L))
    (b : List (Letter L)) : ℝ := ∑ z, sign fast slow P z b

omit [NeZero L] in
lemma ticket_nonneg (μ : Measure Mark) (n : ℕ) (w : List (Letter L)) :
    0 ≤ ticket μ n w := by
  have hs : 0 ≤ (w.map fun a => μ.real {a.2}).prod := by
    apply List.prod_nonneg
    intro v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    exact measureReal_nonneg
  unfold ticket atom
  positivity

omit [NeZero L] in
lemma ticket_perm (μ : Measure Mark) (n : ℕ) (W : WordPair fast slow S P) :
    ticket μ n slow = ticket μ n fast := by
  have h : (slow.map fun a => μ.real {a.2}).prod = (fast.map fun a => μ.real {a.2}).prod := by
    simpa only [List.map_map,Function.comp_def] using
      (W.2.2.1.symm.map (fun g => μ.real {g})).prod_eq
  unfold ticket atom
  rw [W.2.1,h]

omit [NeZero L] in
lemma inside (W : WordPair fast slow S P) {w : List (Letter L)}
    (hw : w = fast ∨ w = slow) (z : ZMod L) :
    ∀ a ∈ w.map (turn z), inRegion P z a = true := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  simp only [inRegion, turn, add_sub_cancel_right, decide_eq_true_eq]
  apply W.2.2.2.2.2.2.1 b
  rcases hw with rfl | rfl
  · exact List.mem_append_left _ hb
  · exact List.mem_append_right _ hb

/-- On a hit the factor F may be read on just the exterior letters. -/
lemma test_hit (W : WordPair fast slow S P) {w : List (Letter L)}
    (hw : w = fast ∨ w = slow) (n : ℕ) (z : ZMod L) (G F : List (Letter L) → ℝ)
    (e : ∀ b, supported μ b → b.filter (inRegion P z) = w.map (turn z) →
      G b = F (b.filter fun a => !(inRegion P z a))) :
    avg L μ (n+fast.length) (fun b => G b * hit w P z b) =
      ticket μ n fast * avg L μ n (vacant (inRegion P z) F) := by
  have hl : (w.map (turn z)).length = fast.length := by
    rw [List.length_map]
    rcases hw with rfl | rfl
    · rfl
    · exact W.2.1.symm
  have ht : ticket μ n (w.map (turn z)) = ticket μ n fast := by
    have e' : ticket μ n (w.map (turn z)) = ticket μ n w := by
      simp only [ticket, atom, List.length_map, List.map_map, Function.comp_def,turn]
    rw [e']
    rcases hw with rfl | rfl
    · rfl
    · exact ticket_perm _ _ W
  have h := interleave μ _ n _ (inside W hw z) F
  rw [hl,ht] at h
  refine Eq.trans (avg_eq _ ?_) h
  intro b hb
  unfold hit matchList
  by_cases h : b.filter (inRegion P z) = w.map (turn z)
  · rw [ite_eq_left h,ite_eq_left h,mul_one,e b hb h]
  · rw [ite_eq_right h,ite_eq_right h,mul_zero]

lemma hit_mean (μ : Measure Mark) [IsProbabilityMeasure μ] (W : WordPair fast slow S P)
    {w : List (Letter L)} (hw : w = fast ∨ w = slow) (n : ℕ) (z : ZMod L) :
    avg L μ (n+fast.length) (hit w P z) =
      ticket μ n fast * avg L μ n (vacant (inRegion P z) (fun _ => 1)) := by
  simpa only [one_mul] using test_hit (μ := μ) W hw n z (fun _ => 1) (fun _ => 1)
    (fun _ _ _ => rfl)

end TetrominoDeposition.FiniteRing.Test
