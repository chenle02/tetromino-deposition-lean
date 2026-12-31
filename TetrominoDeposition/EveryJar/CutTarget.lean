/-
Le Chen. L:jar-cut, statement only: one cut for each mark. Book, Chapter 13 (the search,
E:jar-offer, the lemma). Scores are integers or bottom, for an unreached site. The first two parts
(`CutOrder`, `CutChoice`) have no colours and no paths. The proof of T:ring-sign reads them at
periodic scores.
-/
module

public import TetrominoDeposition.EveryJar.RewardTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.EveryJar

open Graphical Landing

/-- One score for each site. Bottom is the score of an unreached site. -/
abbrev JarBoard := ℤ → WithBot ℤ

/-- The largest score plus top offset over the offsets j in J, at anchor a. -/
def jarBest (g : Mark) (P : JarBoard) (a : ℤ) (J : Finset ℤ) : WithBot ℤ :=
  J.sup fun j => P (a + j) + (jarPeak g j : WithBot ℤ)

/-- The departure score M(a) of E:jar-offer. -/
def jarDepart (g : Mark) (P : JarBoard) (a : ℤ) : WithBot ℤ :=
  jarBest g P a (footprint g)

/-- M_L(a): only the sites through the cut k. -/
def jarLeft (g : Mark) (P : JarBoard) (k a : ℤ) : WithBot ℤ :=
  jarBest g P a ((footprint g).filter fun j => a + j ≤ k)

/-- M_R(a): only the sites after the cut k. -/
def jarRight (g : Mark) (P : JarBoard) (k a : ℤ) : WithBot ℤ :=
  jarBest g P a ((footprint g).filter fun j => k < a + j)

/-- The threshold r_g: the first anchor in [k-w+2, k] with a strict right win, and
k+1 if there is none. -/
def jarThreshold (g : Mark) (P : JarBoard) (k : ℤ) : ℤ :=
  (insert (k + 1) ((Finset.Icc (k - (width g : ℤ) + 2) k).filter
    fun a => jarLeft g P k a < jarRight g P k a)).min' (Finset.insert_nonempty _ _)

/-- The offer M(a) + 1 + b_g(c) at the site y = a + c, bottom at an infinite offset. -/
def jarOffer (g : Mark) (P : JarBoard) (a y : ℤ) : WithBot ℤ :=
  if y - a ∈ readers g then jarDepart g P a + ((1 - (cost g (y - a) : ℤ) : ℤ) : WithBot ℤ)
  else ⊥

/-- A site accepts a finite offer that is at least its old score, ties included. A
letter whose departure score is bottom is ignored. -/
def JarAccepts (g : Mark) (P : JarBoard) (a y : ℤ) : Prop :=
  jarOffer g P a y ≠ ⊥ ∧ P y ≤ jarOffer g P a y

/-- The scores after the letter (a,g): each site keeps the larger score. -/
def jarSpread (g : Mark) (P : JarBoard) (a : ℤ) : JarBoard := fun y =>
  max (P y) (jarOffer g P a y)

/-- After the letter (a,g) the site y is left: an accepting site takes the colour
chosen by the threshold, and every other site keeps its colour. -/
def JarLeftAfter (g : Mark) (P : JarBoard) (k a y : ℤ) : Prop :=
  (JarAccepts g P a y ∧ a < jarThreshold g P k) ∨ (¬JarAccepts g P a y ∧ y ≤ k)

/-- The ends (site, score) of a family of paths after one more letter. A path at a
covered site has to use the letter and earns the reward `weight`. At any other site
it waits. This is one step of `Graphical.Route`, read backwards in time. -/
def JarStep (g : Mark) (a : ℤ) (A : ℤ → ℤ → Prop) (y v : ℤ) : Prop :=
  (y - a ∉ footprint g ∧ A y v) ∨
  ∃ x u, A x u ∧ x - a ∈ footprint g ∧ y - a ∈ readers g ∧ v = u + weight g (x - a) (y - a)

/-- With cut k, every finite score is the score of a path of its colour. The ends of
the left and of the right paths are L and R. -/
def JarAttained (P : JarBoard) (left : ℤ → Prop) (L R : ℤ → ℤ → Prop) : Prop :=
  ∀ y v : ℤ, P y = (v : WithBot ℤ) → (left y → L y v) ∧ (¬left y → R y v)

/-- **L:jar-cut, the order of the wins** (Chapter 13). A strict right win at an anchor and a strict
left win at a later anchor cannot both happen. It is the integer comparison in the proof of
L:jar-cut, stated for every mark, integer score and cut. -/
def CutOrder : Prop :=
  ∀ (g : Mark) (P : JarBoard) (k a a' : ℤ), a < a' →
    jarLeft g P k a < jarRight g P k a → ¬jarRight g P k a' < jarLeft g P k a'

/-- **L:jar-cut, the threshold.** Its range, the scores it reads, and the winners: a
finite departure score is attained on the left before the threshold and on the right
from the threshold on. For every mark, every integer score and every cut. -/
def CutChoice : Prop :=
  ∀ (g : Mark) (k : ℤ),
    (∀ P : JarBoard, k - (width g : ℤ) + 2 ≤ jarThreshold g P k ∧ jarThreshold g P k ≤ k + 1) ∧
    (∀ P P' : JarBoard,
      (∀ x ∈ Finset.Icc (k - (width g : ℤ) + 2) (k + (width g : ℤ) - 1), P x = P' x) →
        jarThreshold g P k = jarThreshold g P' k) ∧
    ∀ (P : JarBoard) (a : ℤ), jarDepart g P a ≠ ⊥ →
      (a < jarThreshold g P k → ∃ j ∈ footprint g, a + j ≤ k ∧
        P (a + j) + (jarPeak g j : WithBot ℤ) = jarDepart g P a) ∧
      (jarThreshold g P k ≤ a → ∃ j ∈ footprint g, k < a + j ∧
        P (a + j) + (jarPeak g j : WithBot ℤ) = jarDepart g P a)

/-- **L:jar-cut, the colours.** After one letter the left sites are again those through
one cut, and every finite score is again the score of a path of its assigned colour. -/
def CutColours : Prop :=
  ∀ (g : Mark) (P : JarBoard) (k a : ℤ) (L R : ℤ → ℤ → Prop),
    JarAttained P (· ≤ k) L R →
      (∃ k' : ℤ, ∀ y, JarLeftAfter g P k a y ↔ y ≤ k') ∧
      JarAttained (jarSpread g P a) (JarLeftAfter g P k a) (JarStep g a L) (JarStep g a R)

/-- **L:jar-cut**, for each of the 40 marked pieces. -/
def JarCut : Prop := CutOrder ∧ CutChoice ∧ CutColours

end TetrominoDeposition.EveryJar
