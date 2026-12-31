/-
Le Chen. T:line-variance (c), the forward search from zero. Book, Chapters 4 and 13.
-/
module

public import TetrominoDeposition.EveryJar.AncestryTarget
public import TetrominoDeposition.Cell.DepthClosure
public import Mathlib.Order.Interval.Set.OrdConnected

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.EveryJar.Ancestry

open Graphical Cell

/-- A single clock event for all markings, times, and both faces. -/
def FiniteRange.{u} : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    ∀ᵐ ω ∂P, ∀ (b : Marks) (T : Time), ∃ R : ℕ, ∀ t : Time, t ≤ T → ∀ closedTop : Bool,
      let D := jarDescendants (N ω) b closedTop t
      D.Finite ∧ OrdConnected D ∧ D ⊆ Icc (-(R : ℤ)) (R : ℤ)

/-- The forward search up to T allows skips. Every route in a smaller window,
including an open upper face, is a witness of its length in this search. -/
private lemma in_range {n : Counts} {b : Marks} {w : Set Time} {T : Time}
    {y q : ℤ} {cs : List ℤ} {k : ℕ}
    (he : ∀ m, seek .input n outputs inputs 0 T 0 m ↔ m ≤ k)
    (hw : w ⊆ Ioc 0 T) (hr : Route n b 0 y w cs 0 q) :
    y ∈ Icc (-((4 * k : ℕ) : ℤ)) ((4 * k : ℕ) : ℤ) := by
  have hl : cs.length ≤ k := (he _).mp
    (route_ahead (k := 0) (all_fit b) hr hw (fun _ _ => trivial))
  have hd := abs_le.mp (route_size hr).1
  exact mem_Icc.mpr (by omega)

theorem finite_range.{u} (hp : JarParentPaths) : FiniteRange.{u} := by
  intro Ω _ P _ N hN
  filter_upwards [(twoSearches.2 Ω P N hN).2] with ω hω
  intro b T
  let k := extent (seek .input (N ω) outputs inputs 0 T 0)
  have he := hω.2.1 .input outputs inputs 0 T bot_le 0
  refine ⟨4 * k, ?_⟩
  intro t ht e
  have hz := ((hp (N ω) hω.1 b).2 t).1 e
  have hw : jarWindow e t ⊆ Ioc 0 T := by
    intro u hu
    cases e
    · exact ⟨hu.1, hu.2.le.trans ht⟩
    · exact ⟨hu.1, hu.2.trans ht⟩
  have sub : jarDescendants (N ω) b e t ⊆ Icc (-((4 * k : ℕ) : ℤ)) ((4 * k : ℕ) : ℤ) := by
    intro y hy
    change jarAncestor (N ω) b e t y = 0 at hy
    have hr := (hz.2.2 y).2.1
    rw [hy] at hr
    exact in_range he hw hr
  exact ⟨(finite_Icc _ _).subset sub,
    (ordConnected_singleton (a := (0 : ℤ))).preimage_mono hz.1, sub⟩

end TetrominoDeposition.EveryJar.Ancestry
