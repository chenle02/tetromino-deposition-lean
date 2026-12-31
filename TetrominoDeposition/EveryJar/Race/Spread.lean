/-
Le Chen. T:line-variance (c), the backward search. Book, Chapter 13, E:jar-offer.
-/
module

public import TetrominoDeposition.EveryJar.RaceTarget
public import TetrominoDeposition.EveryJar.Cut

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter

namespace TetrominoDeposition.EveryJar.Race

open Graphical Landing Cell Cell.Competition

/-- A board gives the exact maxima of a relation of attainable site-score pairs.
A site with no path must have score bottom. -/
def ExactBoard (P : JarBoard) (A : ℤ → ℤ → Prop) : Prop :=
  (∀ x v : ℤ, A x v → (v : WithBot ℤ) ≤ P x) ∧
  (∀ x v : ℤ, P x = (v : WithBot ℤ) → A x v)

lemma point_exact (y : ℤ) : ExactBoard (jarPoint y 0) (fun x v => x = y ∧ v = 0) := by
  constructor
  · rintro _ _ ⟨rfl, rfl⟩
    simp [jarPoint]
  · intro x v hv
    by_cases h : x = y
    · rw [jarPoint, ite_eq_left h] at hv
      exact ⟨h, (WithBot.coe_inj.mp hv).symm⟩
    · simp [jarPoint, h] at hv

/-- The single-colour specialization of the cut theorem gives attainment.
In particular, keeping the old score at a covered site cannot create a
spurious maximum in the search. -/
lemma spread_exact {P : JarBoard} {A : ℤ → ℤ → Prop}
    (hp : ExactBoard P A) (g : Mark) (a : ℤ) :
    ExactBoard (jarSpread g P a) (JarStep g a A) := by
  constructor
  · intro y v hs
    rcases hs with ⟨_, hy⟩ | ⟨x, u, hu, hx, hy, rfl⟩
    · exact le_max_of_le_left (hp.1 _ _ hy)
    rw [jarSpread]
    apply le_max_of_le_right
    rw [jarOffer, ite_eq_left hy]
    have hb := le_jarBest (g := g) (P := P) (a := a) hx
    rw [add_sub_cancel] at hb
    have he : weight g (x - a) (y - a) =
        1 + jarPeak g (x - a) - cost g (y - a) := rfl
    rw [show u + weight g (x - a) (y - a) =
      (u + jarPeak g (x - a)) + (1 - (cost g (y - a) : ℤ)) by omega,
      WithBot.coe_add, WithBot.coe_add]
    exact add_le_add ((add_le_add (hp.1 x u hu) le_rfl).trans hb) le_rfl
  · intro y v hv
    have ht : JarAttained P (· ≤ 0) A A :=
      fun x u h => ⟨fun _ => hp.2 x u h, fun _ => hp.2 x u h⟩
    have ha := (jar_cut_colours g P 0 a A A ht).2 y v hv
    exact (em _).elim ha.1 ha.2

end TetrominoDeposition.EveryJar.Race
