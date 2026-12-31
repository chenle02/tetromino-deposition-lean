/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Read the strip supremum
from the word, including the stays. Adapted from Cell.PhysicalConfinement modules ReaderValue,
ReaderMaximum and Reader.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofFaces

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Strip

open Cell Endgame Function Cell.PhysicalConfinement Cell.Chord
open scoped ENNReal

def StripReader : Prop :=
  ∀ (t : Time), 0 < (t : ℝ) → ∀ (z v₀ b ζ K : ℝ), 0 < b → 0 < ζ →
    ∃ F : Counts × Bits → ℝ, Measurable F ∧
      (∀ X, good X.1 →
        IsGreatest (physicalStripValues X.1 Upright.M 0 t z v₀ b ζ K) (F X)) ∧
      (∀ X Y, good X.1 → good Y.1 → sameExterior t (excluded t z b ζ) X Y → F X = F Y)

section

variable {t : Time} {z v b ζ K : ℝ}

open scoped Classical in
/-- The second argument codes a word by its output and launch choices.
Unsuccessful searches and the empty family leave the floor in place. -/
def candidate (t : Time) (z v b ζ K : ℝ) (X : Counts × Bits) (j : ℤ × List ℤ) :=
  if avoidIndex (excluded t z b ζ) X.1 full t true t j.1 j.2 then
    max (-K) (((4 * Sh.reward (3/4) j.2) - t * v) / b)
  else -K

def value (t : Time) (z v b ζ K : ℝ) (X : Counts × Bits) :=
  ⨆ j, candidate t z v b ζ K X j

lemma value_meas : Measurable (value t z v b ζ K) := by
  unfold value candidate
  refine Measurable.iSup fun j => Measurable.ite ?_ measurable_const measurable_const
  exact (Reader.word_meas (t := t) (z := z) (b := b) (ζ := ζ)
    (q := fun _ => t) measurable_const true j.1 j.2).preimage
    (measurable_fst.prodMk (measurable_const (a := full)))

lemma value_same {X Y : Counts × Bits} (hx : good X.1) (hy : good Y.1)
    (he : sameExterior t (excluded t z b ζ) X Y) :
    value t z v b ζ K X = value t z v b ζ K Y := by
  classical
  unfold value
  refine iSup_congr fun j => ?_
  unfold candidate
  refine if_congr ?_ rfl rfl
  rw [avoid_index_iff hx.1 le_rfl,avoid_index_iff hy.1 le_rfl]
  exact ⟨exterior_avoid (full_agree he) le_rfl,exterior_avoid (full_agree he.symm) le_rfl⟩

variable {X : Counts × Bits}

/-- Each possible output belongs to a finite integer interval. For
each such output there are finitely many paths of this duration. -/
lemma finite_values (hx : good X.1) :
    (physicalStripValues X.1 Upright.M 0 t z v b ζ K).Finite := by
  let L := 4 * ζ * b ^ 2
  let S := Icc ⌈z - L⌉ ⌊z + L⌋
  let pay := fun p : List ℤ × ℤ × ℤ => ((p.2.2:ℝ) - t * v) / b
  have hf : (⋃ y ∈ S, pay '' routes X.1 Upright.M 0 t y).Finite :=
    (finite_Icc _ _).biUnion fun y _ =>
      ((path_formula hx Upright.M 0 t bot_le y).1.image pay)
  unfold physicalStripValues
  rw [zero_add]
  apply Set.Finite.insert
  refine hf.subset ?_
  rintro u ⟨x,y,q,l,h,hs,rfl⟩
  obtain ⟨hl,hr⟩ := abs_le.mp (strip_start (w := 0) (by simpa using h) (by simpa using hs))
  have hy : y ∈ S := ⟨Int.ceil_le.mpr (by unfold L; linarith),
    Int.le_floor.mpr (by unfold L; linarith)⟩
  exact mem_biUnion hy ⟨(l,x,q),h,rfl⟩

lemma reward_eq {n : Counts} {x y q : ℤ} {l : List ℤ}
    (h : Route n Upright.M 0 y (Ioc 0 t) l x q) :
    (q : ℝ) = 4 * Sh.reward (3/4) l := by
  linarith only [(Upright.forward h).2]

lemma candidate_mem (hx : good X.1) (j : ℤ × List ℤ) :
    candidate t z v b ζ K X j ∈ physicalStripValues X.1 Upright.M 0 t z v b ζ K := by
  unfold candidate physicalStripValues
  rw [zero_add]
  split
  next hj =>
    have ha := (avoid_index_iff hx.1 le_rfl).mp hj
    obtain ⟨x,_,hr⟩ := avoiding_route ha
    obtain ⟨q,h,_⟩ := Upright.backward hr
    rcases max_choice (-K) (((4 * Sh.reward (3/4) j.2) - t * v) / b) with he|he
    · exact Or.inl he
    exact Or.inr ⟨x,j.1,q,j.2,h,(strip_iff h).mpr ha,by rw [he,reward_eq h]⟩
  next => exact Or.inl rfl

lemma candidate_ge (hx : good X.1) {u : ℝ}
    (hu : u ∈ physicalStripValues X.1 Upright.M 0 t z v b ζ K) :
    ∃ j, u ≤ candidate t z v b ζ K X j := by
  unfold physicalStripValues at hu
  rw [zero_add] at hu
  rcases hu with rfl | ⟨x,y,q,l,h,hs,rfl⟩
  · refine ⟨(0,[]),?_⟩
    unfold candidate
    split
    · exact le_max_left _ _
    exact le_rfl
  refine ⟨(y,l),?_⟩
  have hi := (avoid_index_iff hx.1 le_rfl).mpr ((strip_iff h).mp hs)
  rw [candidate, ite_eq_left hi, reward_eq h]
  exact le_max_right _ _
end

/-- On good records the countable reader has finite range over its
indices. The default is an actual candidate even for an empty strip. -/
theorem stripReader : StripReader := by
  intro t _ z v b ζ K _ _
  refine ⟨value t z v b ζ K, value_meas, ?_,
    fun _ _ hx hy he => value_same hx hy he⟩
  intro X hx
  let S := physicalStripValues X.1 Upright.M 0 t z v b ζ K
  have hs : S.Finite := finite_values hx
  obtain ⟨u,hu⟩ := hs.isCompact.exists_isGreatest ⟨-K,Or.inl rfl⟩
  have hb : ∀ j, candidate t z v b ζ K X j ≤ u := fun j => hu.2 (candidate_mem hx j)
  have he : value t z v b ζ K X = u := by
    refine le_antisymm (ciSup_le hb) ?_
    obtain ⟨j,hj⟩ := candidate_ge hx hu.1
    exact hj.trans (le_ciSup ⟨u, by rintro _ ⟨i,rfl⟩; exact hb i⟩ j)
  rw [he]
  exact hu

end Strip

end TetrominoDeposition.Sh.Upright.Ratios
