/-
Le Chen. T:sh-order, I15a. The two allowed experiments at each bond. Book, Chapter 20.
The list translation follows Sh/FlatComparison/Pair.lean (SQ2 M1).
-/
module

public import TetrominoDeposition.Sh.UprightFlatMixedTarget
public import TetrominoDeposition.Sh.UprightFlatMixedProofPrices
public import TetrominoDeposition.Sh.UprightFlatMixedProofCompare
public import TetrominoDeposition.Gaussian.FlatMixedClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.FlatSubtraction

open Graphical Gaussian Gaussian.FlatProof
open Shells.Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- Translate the first experiment by the negative of its last site.
The second already has a zero start. At the end both prices and the
product are read in the original coordinates. -/
lemma subtract_at {S : Scales} {n m d j : ℕ} {ζ a E : ℝ}
    (hp : IntegratedPrice.{u}) (hm : PriceMass.{u}) (hN : Clocks P N)
    (hc : CompareAt S P N n ζ a E) (hm1 : 1 ≤ m) (h2mn : 2*m ≤ n)
    (ha : 0 < a) (hWm : (m:ℝ) ≤ S.W n) (hd : 1 ≤ d)
    (hgap : (n:ℝ)^(-a)*S.W n/4 ≤ (d:ℝ))
    {I : Finset ℤ} (hi : I.Nonempty) (hsub : I ⊆ Finset.Icc (-(m : ℤ)) 0)
    (f : ℤ → ℝ) (hj : d ≤ j) (hjm : j < m) :
    Subtraction P N (horizonOf ζ n) I hi f j E := by
  have hn : 1 ≤ n := by omega
  have ht : 0 < horizonOf ζ n := Real.toNNReal_pos.mpr (by positivity)
  let t := I.max' hi
  obtain ⟨hlo, he⟩ := shifted_list_subset_and_max hi hsub
  have hmem : t ∈ I := I.max'_mem hi
  obtain ⟨htlo, hthi⟩ := Finset.mem_Icc.mp (hsub hmem)
  obtain ⟨hleft, hright⟩ := (allowed_pair (W := fun k : ℕ => S.W k) (f := f)
    hn h2mn ha hWm hi hsub hlo he hthi htlo hd hgap le_rfl (Finset.mem_Ico.mpr ⟨hj,hjm⟩)).2.2
  have hj₀ : (0:ℤ) < j := by omega
  have ordered : ∀ i ∈ I, i < (j:ℤ) :=
    fun i h => ((Finset.mem_Icc.mp (hsub h)).2).trans_lt hj₀
  have shifted : ∀ i ∈ I.image (fun i => i-t), i < (j:ℤ)-t := by
    intro i hu
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hu
    exact sub_lt_sub_right (ordered k hk) _
  obtain ⟨pl,el⟩ := sorted hp hm hN ht (hi.image _) (fun i => f (i+t)) shifted n a
  obtain ⟨pr,er⟩ := sorted hp hm hN ht (Finset.singleton_nonempty 0) (fun _ => 0)
    (j := j) (by simpa using hj₀) n a
  refine subtract_price hp hm hN ht hi f ordered hj₀ ?_
  rw [← er, ← translate_price hp hm hN ht hi f ordered t, ← el]
  exact hc _ _ hright hleft pr pl

end TetrominoDeposition.Sh.Upright.FlatSubtraction
