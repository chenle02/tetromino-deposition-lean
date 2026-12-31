/-
Le Chen. The sticky layer: trajectories and backward paths driven by a noise at each site and
by rate-one clocks. Book, Chapters 1 and 14.
-/
module

public import TetrominoDeposition.Graphical.Target

@[expose] public section
noncomputable section

open Function Set
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Profile ring)

/-- One real path per site. -/
abbrev Noise := ℤ → Time → ℝ

/-- A trajectory from the profile f. Between rings of its own clock a site follows its
noise. At a ring it takes the largest of the three heights just before, its own with the
reward r added. -/
def NoisePath (r : ℝ) (n : Counts) (w : Noise) (f : Profile ℝ) (h : ℤ → Time → ℝ) : Prop :=
  ∀ i, h i 0 = f i ∧ IsCadlag (h i) ∧
    (∀ s t, s ≤ t → n i s = n i t → h i t - h i s = w i t - w i s) ∧
    ∀ t, 0 < t → leftLim (n i) t < n i t →
      h i t = max (leftLim (h i) t + r) (max (leftLim (h (i - 1)) t) (leftLim (h (i + 1)) t))

/-- The times searched from the age t down to the cut a. The age t is included only at the
output, the cut never. -/
def window (closed : Bool) (a t : Time) : Set Time := if closed then Ioc a t else Ioo a t

/-- The noise at the upper end of the window. -/
def topValue (closed : Bool) (w : Time → ℝ) (t : Time) : ℝ := if closed then w t else leftLim w t

/-- A path traced backwards from the site x at age t down to the cut a. It records its steps,
one at each ring it meets, its site y at the cut and its reward. It stays at x down to the last
ring there, and then reads x - 1, x or x + 1 just before that ring. -/
inductive NoiseRoute (r : ℝ) (n : Counts) (w : Noise) (a : Time) :
    Bool → Time → ℤ → List ℤ → ℤ → ℝ → Prop
  | stop {e t x} (none : ∀ v ∈ window e a t, ¬ ring n x v) :
      NoiseRoute r n w a e t x [] x (topValue e (w x) t - w x a)
  | step {e t x u c rest y q} (hu : u ∈ window e a t) (hit : ring n x u)
      (last : ∀ v ∈ window e a t, ring n x v → v ≤ u) (hc : c = -1 ∨ c = 0 ∨ c = 1)
      (tail : NoiseRoute r n w a false u (x + c) rest y q) :
      NoiseRoute r n w a e t x (c :: rest) y
        (topValue e (w x) t - w x u + (if c = 0 then r else 0) + q)

end TetrominoDeposition.Mix
