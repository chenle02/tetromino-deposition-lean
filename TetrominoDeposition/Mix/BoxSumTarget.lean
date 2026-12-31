/-
Le Chen. The sum over old shapes, deleted layers and places of the new launch, for one box and
one window: two statements only. SlabPlaces counts the slab words with every place of
the launch. BoxSum compares the mass of a set of regular shapes with the mass of the words
made from them. Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.RegularTarget
public import TetrominoDeposition.Mix.ShapeColumn

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Slab words of n letters that fit the place a of the launch at the vacancy o. After a letters
o is ahead of z by w. In the whole slab z leads all sites but o and has a count of at least K. -/
def placeWords (n a w K : ℕ) (o z : ι) : Finset (Fin n → ι) :=
  univ.filter fun f =>
    (univ.filter fun k : Fin n => k.val < a ∧ f k = z).card + w ≤
        (univ.filter fun k : Fin n => k.val < a ∧ f k = o).card ∧
      (∀ j, j ≠ o → tally f j ≤ tally f z) ∧ K ≤ tally f z

/-- **All places.** Over the places of the launch the slab words number at least K/(C L²) times
all words. The slab has one letter less than K layers, since the launch takes one letter. -/
def SlabPlaces : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (o z : ZMod L) (K w : ℕ), z ≠ o →
    C*Real.log (2*L) ≤ K → C*w^2*Real.log (2*L) ≤ K →
    (K:ℝ)*(L:ℝ)^(L*K-1) ≤
      C*(L:ℝ)^2*∑ a ∈ range (L*K), ((placeWords (L*K-1) a w K o z).card : ℝ)

/-- An old shape cut at the sticky launch i of the first crossing, with the site z of the path. -/
structure Mark (ι : Type*) where
  n : ι → ℕ
  t : List (ι × (ι → ℕ))
  i : ι
  n' : ι → ℕ
  t' : List (ι × (ι → ℕ))
  z : ι

def Mark.whole (m : Mark ι) : Shape ι := (m.n,m.t ++ (m.i,m.n') :: m.t')

/-- The complete layers of a run with a mean of at least r, and zero for a shorter run. -/
def longLayers (r : ℝ) (n : ι → ℕ) : ℕ := by
  classical exact if r ≤ runMean n then trials n else 0

/-- The mark makes the word W with the crossing launch after l letters: layers are deleted, the
slab f follows the crossing launch, and it meets the conditions of `window_profit`. -/
def Mark.makes (m : Mark ι) (o : ι) (w l : ℕ) (W : List (ι × Bool)) : Prop :=
  ∃ (q : Plan ι) (U V : List (ι × Bool)) (f : Fin (q.a+q.b) → ι),
    (q.n = m.n ∧ oldRuns q.D = m.t ∧ q.i = m.i ∧ q.n' = m.n' ∧ oldRuns q.D' = m.t') ∧
    q.ok ∧ U.length = l ∧
    shape U = (fun j => q.n j - q.k,newRuns q.D) ∧
    shape V = (fun j => q.n' j - q.k',newRuns q.D') ∧
    W = U ++ (q.i,true) :: (slabList q.a q.b o f ++ V) ∧
    f ∈ slabWords q.a q.b w o m.z ∧ lost q.k q.D + lost q.k' q.D' ≤ tally f m.z

/-- **The sum for one box and one window.** E is a set of regular old shapes, each with one mark.
S contains all words made from them, and the place of the crossing launch is a function of the new
word. The deletion rate a has a L² Λ ≤ 1, and there are at least V complete layers in long runs. -/
def BoxSum : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (α : unitInterval) (h : Time) (o : ZMod L)
    (a r V Λ : ℝ) (w : ℕ) (E : Finset (Mark (ZMod L))) (S : Finset (List (Label L)))
    (place : List (Label L) → ℕ),
    0 < a → a ≤ 1/8 → 1 ≤ Λ → a*Λ*(L:ℝ)^2 ≤ 1 → a*Λ*L*r ≤ 1 →
    C*Real.log (2*L) ≤ r → C*Real.log (2*L) ≤ a*V → C*w^2*Real.log (2*L) ≤ a*V →
    Set.InjOn Mark.whole (E : Set (Mark (ZMod L))) →
    (∀ m ∈ E, m.z ≠ o ∧ RegularShape Λ r m.whole ∧
      V ≤ longLayers r m.whole.1 + (m.whole.2.map fun q => (longLayers r q.2 : ℝ)).sum) →
    (∀ m ∈ E, ∀ l W, m.makes o w l W → W ∈ S ∧ place W = l) →
    (α:ℝ)*(a*V)*∑ m ∈ E, shapeMass α h m.whole ≤ C*(L:ℝ)^3*∑ W ∈ S, wordMass α h W

end TetrominoDeposition.Mix
