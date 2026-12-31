/-
Le Chen. Locate the first shared optimum on a given word. Book, Chapter 20. Testing
every earlier split gives uniqueness without any tie-breaking choice of a path.
-/
module
public import TetrominoDeposition.Sh.Lower.Contest

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
namespace TetrominoDeposition.Sh.Lower
open Graphical Cell.Competition

def meetWord (y a : ℤ) (U V : List Letter) : Prop :=
  let x := read (U ++ V) 0
  shared (contest y a U).original (read V) x x

def turned (y a : ℤ) (U : List Letter) (z : Letter) (V : List Letter) : Prop :=
  (∀ C D, U = C ++ D → ¬ meetWord y a C (D ++ z :: V)) ∧ meetWord y a (U ++ [z]) V

variable {y a : ℤ} {A B C D : List Letter} {z z' : Letter}

lemma separate (hy : 1 ≤ y) (a : ℤ) (B : List Letter) : ¬ meetWord y a [] B := by
  rintro ⟨j,h₀,h₁⟩
  change (if j = 0 then (0:Value) else ⊥) + _ = (_:ℝ) at h₀
  change (if j = y then ((a:ℝ):Value) else ⊥) + _ = (_:ℝ) at h₁
  by_cases hj : j = 0
  · simp [show j ≠ y by omega] at h₁
  · simp [hj] at h₀

lemma first_turn (hy : 1 ≤ y) (h : meetWord y a A B) :
    ∃ C z D, A = C ++ z :: D ∧ turned y a C z (D ++ B) := by
  classical
  let P := fun n : ℕ => ∃ U V, A = U ++ V ∧ U.length = n ∧ meetWord y a U (V ++ B)
  have ex : ∃ n, P n := ⟨_,A,[],List.append_nil A |>.symm,rfl,h⟩
  obtain ⟨U,V,hA,hU,hV⟩ := Nat.find_spec ex
  induction U using List.reverseRecOn with
  | nil => exact (separate hy a _ hV).elim
  | append_singleton U z _ =>
    refine ⟨U,z,V,by simpa using hA,?_,hV⟩
    intro C D he hbad
    have hlt : C.length < Nat.find ex := by
      rw [← hU,he,List.length_append,List.length_append,List.length_singleton]
      omega
    exact Nat.find_min ex hlt ⟨C,D ++ z :: V,by simpa [he] using hA,rfl,by simpa using hbad⟩

private lemma not_later {E : List Letter} (g : turned y a A z B)
    (hg : turned y a C z' D) (hC : C = A ++ E) (hE : z :: B = E ++ z' :: D) : E = [] := by
  cases E with
  | nil => rfl
  | cons l E =>
    obtain ⟨rfl,he⟩ := List.cons.inj hE
    subst B
    exact (hg.1 (A ++ [z]) E (by simpa using hC) g.2).elim

lemma turn_unique (g : turned y a A z B) (hg : turned y a C z' D)
    (hw : A ++ z :: B = C ++ z' :: D) : A = C ∧ z = z' ∧ B = D := by
  have e : A = C := by
    rcases List.append_eq_append_iff.mp hw with ⟨E,he,hE⟩|⟨E,he,hE⟩
    · rw [not_later g hg he hE,List.append_nil] at he
      exact he.symm
    · rw [not_later hg g he hE,List.append_nil] at he
      exact he
  subst C
  exact ⟨rfl,List.cons.inj (List.append_cancel_left hw)⟩

end TetrominoDeposition.Sh.Lower
