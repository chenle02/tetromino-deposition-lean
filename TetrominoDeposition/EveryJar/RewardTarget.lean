/-
Le Chen. L:jar-reward, statement only: the rewards of one launch, for each of the 40 marked
pieces. Book, Chapter 13 (the offsets and the lemma); offsets E:contact-offsets, Chapter 2. The
reward 1 + top_j + b_g(c) is `Graphical.weight g j c`, and b_g(c) is `-cost g c` at the finite
offsets, which are `readers g`.
-/
module

public import TetrominoDeposition.Landing.Target

@[expose] public section
noncomputable section

namespace TetrominoDeposition.EveryJar

open Graphical Landing

/-- The top row offset of column j of the piece (zero off the footprint). -/
def jarPeak (g : Mark) (j : ℤ) : ℤ := ((rows g j).sup id : ℕ)

/-- The conventions of the section, Chapter 13: the written columns, the finite offsets for each
rule, the two exterior coefficients under E and the bound inside the piece. -/
def JarOffsets : Prop :=
  ∀ g : Mark, 1 ≤ width g ∧ width g ≤ 4 ∧
    footprint g = Finset.Icc 0 ((width g : ℤ) - 1) ∧
    (g.2 = false → readers g = Finset.Icc 0 ((width g : ℤ) - 1)) ∧
    (g.2 = true → readers g = Finset.Icc (-1) (width g : ℤ) ∧
      cost g (-1) = 1 + bottom g 0 ∧
      cost g (width g) = 1 + bottom g ((width g : ℤ) - 1)) ∧
    ∀ c ∈ footprint g, cost g c ≤ bottom g c

/-- **L:jar-reward.** A step from a covered column to itself or to an adjacent covered
column earns at least one. Under E a step from an end column to its exterior neighbour
earns at least zero. At width three the tops satisfy E:jar-tops, and at width four
they are constant. -/
def JarReward : Prop :=
  ∀ g : Mark,
    (∀ j ∈ footprint g, ∀ c ∈ footprint g, |c - j| ≤ 1 →
      c ∈ readers g ∧ 1 ≤ weight g j c) ∧
    (g.2 = true →
      (-1 ∈ readers g ∧ 0 ≤ weight g 0 (-1)) ∧
      ((width g : ℤ) ∈ readers g ∧ 0 ≤ weight g ((width g : ℤ) - 1) (width g))) ∧
    (width g = 3 → jarPeak g 0 + jarPeak g 2 - 2 * jarPeak g 1 ≤ 1) ∧
    (width g = 4 → ∀ i ∈ footprint g, ∀ j ∈ footprint g, jarPeak g i = jarPeak g j)

end TetrominoDeposition.EveryJar
