/-
Le Chen. T:line-variance. L:jar-local and the fixed cut in L:jar-spacing. Book, Chapter 13.
Statement only.
-/
module

public import TetrominoDeposition.EveryJar.AncestryTarget
public import TetrominoDeposition.EveryJar.ClockTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.SelectedGain

open Graphical EveryJar

/-- Forward height update, as in the cons case of jarWordHeight. -/
def update (z : JarLetter) (h : Profile ℕ) : Profile ℕ := fun y =>
  if y - z.1 ∈ footprint z.2 then raise z.2 (y - z.1) (shift z.1 h) else h y

/-- The selected parent in absolute coordinates, using the heights before z. -/
def parent (z : JarLetter) (h : Profile ℕ) : ℤ → ℤ :=
  jarParent z.1 z.2 (shift z.1 h)

/-- An ordinary launch, read in backward order. -/
def ordinary (z : JarLetter) : JarLaunch := (some z.1, z.2)

def back (s : JarState) (z : JarLetter) : JarState := jarRead s (ordinary z)

/-- The reassigned anchor of the ordinary letter in the enlarged word. -/
def copySite (s : JarState) (z : JarLetter) : ℤ :=
  jarAssign (jarThreshold z.2 s.1 s.2) (some z.1)

/-- The colours include sites with score bottom. -/
def agree (a : ℤ) (s r : JarState) : Prop :=
  ∀ x : ℤ, |x - a| ≤ 8 → s.1 x = r.1 x ∧ (x ≤ s.2 ↔ x ≤ r.2)

/-- Possible cut positions on the insertion side of the last change. -/
def nearCut (a i : ℤ) : Prop := a - 2 ≤ i ∧ i ≤ a + 4

/-- The radius-eight local data, and the effects of exchanging two letters.
The forward swap also applies to copies and inserted letters at shifted anchors. -/
structure LocalLetters : Prop where
  forward_read : ∀ (z : JarLetter) (h h' : Profile ℕ),
    (∀ x : ℤ, |x - z.1| ≤ 8 → h x = h' x) →
    parent z h = parent z h' ∧
    ∀ x : ℤ, |x - z.1| ≤ 8 → update z h x = update z h' x
  forward_write : ∀ (z : JarLetter) (h : Profile ℕ) (x : ℤ),
    (4 < |x - z.1| → update z h x = h x ∧ parent z h x = x) ∧
    (x - z.1 ∈ footprint z.2 → z.1 - 1 ≤ parent z h x ∧ parent z h x ≤ z.1 + 4)
  forward_swap : ∀ (z w : JarLetter), 12 < |z.1 - w.1| → ∀ h : Profile ℕ,
    update z (update w h) = update w (update z h) ∧
    ∀ x : ℤ, parent w h (parent z (update w h) x) = parent z h (parent w (update z h) x)
  backward_read : ∀ (z : JarLetter) (s r : JarState), agree z.1 s r →
    copySite s z = copySite r z ∧ agree z.1 (back s z) (back r z)
  backward_write : ∀ (z : JarLetter) (s : JarState) (x : ℤ), 4 < |x - z.1| →
    (back s z).1 x = s.1 x ∧ (x ≤ (back s z).2 ↔ x ≤ s.2)
  backward_swap : ∀ (z w : JarLetter), 20 < |z.1 - w.1| → ∀ s : JarState,
    back (back s z) w = back (back s w) z ∧
    copySite (back s z) w = copySite s w ∧ copySite (back s w) z = copySite s z
  /-- In a departure the known cut is at the end of the interval.
  In a wait it is at the beginning. The conclusion holds at every split. -/
  gap : ∀ (a : ℤ) (s : JarState) (L : List JarLetter),
    (∀ z ∈ L, 20 < |z.1 - a|) →
    (nearCut a s.2 ∨ nearCut a (L.foldl back s).2) →
    ∀ U V : List JarLetter, L = U ++ V →
      let r := U.foldl back s
      r.2 = s.2 ∧ (∀ x : ℤ, |x - a| ≤ 8 → r.1 x = s.1 x) ∧
      ∀ g : Mark, jarThreshold g r.1 r.2 = jarThreshold g s.1 s.2

/-- C0 supplies offsets and threshold tests, C1 the selected parent,
and C8 the formula for the updated cut. -/
def LocalFromRules : Prop :=
  JarOffsets → JarParentRule → CutChoice → JarNextCut → LocalLetters

end TetrominoDeposition.LineVariance.SelectedGain
