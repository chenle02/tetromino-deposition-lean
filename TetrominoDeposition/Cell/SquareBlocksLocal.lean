/-
Le Chen. The confined height reads only the launches near its endpoint. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalPaths
public import TetrominoDeposition.Cell.AvoidRoute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.SquareBlocksProof

open Graphical Endgame

variable {n n' : Counts} {b b' : Bits} {s t : Time} {y : ℤ} {r : ℝ}

/-- The launches at sites within r of y during (0,t] agree. -/
def SameNear (y : ℤ) (r : ℝ) (t : Time) (n : Counts) (b : Bits) (n' : Counts) (b' : Bits) :
    Prop :=
  ∀ z : ℤ, distance z y ≤ r → ∀ u ∈ Ioc 0 t, ∀ g,
    fires n (marks b) z u g ↔ fires n' (marks b') z u g

lemma SameNear.symm (h : SameNear y r t n b n' b') : SameNear y r t n' b' n b :=
  fun z hz u hu g => (h z hz u hu g).symm

lemma cover_near (h : SameNear y r t n b n' b') {x : ℤ} (hx : distance x y ≤ r) {u : Time}
    (hu : u ∈ Ioc 0 t) (hc : cover n' (marks b') x u) : cover n (marks b) x u := by
  have h1 := cover_iff.mp hc
  exact cover_iff.mpr ((h x hx u hu _).mpr ⟨h1, rfl⟩).1

lemma route_near (h : SameNear y r t n b n' b') {x x' q : ℤ} {w : Set Time} {cs : List ℤ}
    (hp : Route n (marks b) 0 x w cs x' q) (hw : w ⊆ Ioc 0 t)
    (hr : ∀ a d : List ℤ, cs = a ++ d → distance (x + a.sum) y ≤ r) :
    Route n' (marks b') 0 x w cs x' q := by
  induction hp with
  | @stop x w hn =>
    have hx : distance x y ≤ r := by simpa using hr [] [] rfl
    exact .stop fun u hu hc => hn u hu (cover_near h hx (hw hu) hc)
  | @step x w u a g c l x' k hu hf hit hm hc ht ih =>
    have hx : distance x y ≤ r := by simpa using hr [] _ rfl
    have ha := (fits_launch (cell_fit b) hf hit hc).1
    have hay : x = a := sub_eq_zero.mp (Finset.mem_singleton.mp ha)
    subst hay
    refine .step hu ((h x hx u (hw hu) g).mp hf) hit
      (fun v hv hg => hm v hv (cover_near h hx (hw hv) hg)) hc
      (ih (fun v hv => ⟨hv.1, hv.2.le.trans (hw hu).2⟩) fun a d e => ?_)
    have := hr (c :: a) d (by rw [e, List.cons_append])
    rwa [List.sum_cons, ← add_assoc] at this

/-- Equal launches near y give equal confined heights, for every profile. -/
lemma limited_near (h : SameNear y r s n b n' b') (X : Profile ℝ) :
    limited .path y r n b s X = limited .path y r n' b' s X := by
  have h1 : {p ∈ routes n (marks b) 0 s y | Within .path y r p} =
      {p ∈ routes n' (marks b') 0 s y | Within .path y r p} := by
    ext p
    exact ⟨fun hp => ⟨route_near h hp.1 le_rfl hp.2, hp.2⟩,
      fun hp => ⟨route_near h.symm hp.1 le_rfl hp.2, hp.2⟩⟩
  rw [limited, limited, h1]

end TetrominoDeposition.Cell.SquareBlocksProof
