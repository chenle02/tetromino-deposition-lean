/-
Le Chen. From guarded finite tests to the penalty on all real suffixes. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ReadGrid
public import TetrominoDeposition.Ages.GridGuardBound
public import TetrominoDeposition.Ages.SuffixExcess
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {e r u l ξ B z C : ℝ} {F : Finset ℤ}

/-- The tests need not be increasing. Use the increasing events that
every test from index n onwards succeeds. -/
lemma reads_eventual_bound {Y : Ω → ClockField} {A : ℕ → Set Ω} {E : Set Ω}
    (ha : ∀ n, X.Reads Y (A n)) (hb : ∀ n, X.law.real (A n) ≤ C)
    (hs : ∀ n, A n ⊆ E) (he : ∀ᵐ ω ∂X.law, ω ∈ E → ∀ᶠ n in atTop, ω ∈ A n) :
    X.Reads Y E ∧ X.law.real E ≤ C := by
  let D (n : ℕ) := {ω | ∀ m ≥ n, ω ∈ A m}
  have hd : Monotone D := fun _ _ h _ hω m hm => hω m (h.trans hm)
  have hd' (n : ℕ) : D n ⊆ A n := fun _ hω => hω n le_rfl
  have hi : E ≤ᵐ[X.law] ⋃ n, D n := by
    filter_upwards [he] with ω hω h
    exact mem_iUnion.mpr (eventually_atTop.mp (hω h))
  constructor
  · refine (reads_iUnion ha).congr ?_
    filter_upwards [hi] with ω hω
    constructor
    · intro h
      obtain ⟨n,hn⟩ := mem_iUnion.mp (hω h)
      exact mem_iUnion.mpr ⟨n,hd' n hn⟩
    · exact fun h => iUnion_subset hs h
  · refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hi)) ?_
    have ht := (ENNReal.tendsto_toReal (measure_ne_top X.law _)).comp
      (tendsto_measure_iUnion_atTop (μ := X.law) hd)
    exact le_of_tendsto ht (Eventually.of_forall fun n => (measureReal_mono (hd' n)).trans (hb n))

lemma grid_limit (h : LineInput.{v}) (hk : X.KernelInput) (hr : 0 ≤ r) (hre : r ≤ e)
    (hp : |u+l| ≤ 2) (hm : |u-l| ≤ 2) (hB : 4 ≤ B)
    (hb : ∀ n, X.law.real (X.safeExcess e u l ξ B z (suffixGrid r n) F) ≤ C) :
    X.law.real {ω | ∃ p ∈ Icc 0 r, ∃ y ∈ F, ∃ x q, X.HasScore (e-p) p u x y ω q ∧
      z*B < q - p*X.speed u + l/2 * |(x:ℝ) - y - ξ*p|} ≤ C := by
  have hg (n : ℕ) : ∀ p ∈ suffixGrid r n, p ∈ Icc 0 e := by
    intro p hmem
    have ht := suffixGrid_bounds hr hmem
    exact ⟨ht.1,ht.2.trans hre⟩
  refine (reads_eventual_bound (fun n => safeExcess_reads h hk (hg n) u l ξ B z F)
    hb ?_ ?_).2
  · rintro n ω ⟨p,hp',y,hy,_,he⟩
    exact ⟨p,suffixGrid_bounds hr hp',y,hy,he⟩
  filter_upwards [hk.1] with ω hω he
  obtain ⟨k,p,hp',y,hy,hex⟩ :=
    (suffix_excess_grid hω.1 hr hre F u (X.speed u) (l/2) ξ (z*B)).mp he
  filter_upwards [eventually_ge_atTop k,
    guard_eventually hω.1 hr hre F (X.speed u+l*ξ) hp hB,
    guard_eventually hω.1 hr hre F (X.speed u-l*ξ) hm hB] with n hn h₁ h₂
  exact ⟨p,suffixGrid_mono r hn hp',y,hy,⟨h₁ y hy,h₂ y hy⟩,hex⟩

end TetrominoDeposition.Ages.Diagram
