/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Regular radii. Adapted from Sh.Refill.RegularGrid
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofRounded
public import TetrominoDeposition.Shells.Variables.Counting
public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {S : Scales} {ρ ζ e J K : ℝ} {d : Data}

lemma nonempty_scales (hρ : ρ ∈ Ioo 0 (1/2)) :
    ∀ᶠ n : ℝ in atTop, (scales ρ n).Nonempty := by
  let a : ℝ := ((1-ρ/4)-(1-ρ/2))/Real.log 2
  have ha : 0 < a := div_pos (by linarith [hρ.1]) (Real.log_pos one_lt_two)
  filter_upwards [eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop (2/a)] with n hn ht
  have h : a * Real.log n - 1 ≤ ((scales ρ n).card:ℝ) :=
    Variables.indices_size (d := 1-ρ/2) (e := 1-ρ/4)
      (by linarith [hρ.2]) (by linarith [hρ.1]) hn
  have hc : 0 < ((scales ρ n).card:ℝ) := by linarith [(div_le_iff₀' ha).mp ht]
  exact Finset.card_pos.mp (by exact_mod_cast hc)

def snapped (z : ℤ × ℤ) : Cut := (z.1,z.2)

lemma to_origin {z : ℤ × ℤ} {o : Cut} (ho : origin o = z) :
    snapped z = ((⌊o.1⌋:ℝ),o.2) ∧ |(⌊o.1⌋:ℝ)-o.1| ≤ 1 ∧ origin o = origin (snapped z) := by
  subst z
  exact ⟨rfl,abs_le.mpr (by constructor <;> linarith [Int.floor_le o.1,Int.lt_floor_add_one o.1]),
    by simp [origin,snapped]⟩

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma grid (hN : Clocks P N) (hd : Regime S ρ ζ d) (hz : ζ ≤ 1) (he : 0 < e)
    (hk : 0 < K) {R : Cut → Ω → Prop}
    (h : ∀ z ∈ origins d, ∃ E : Set Ω, MeasurableSet E ∧
      P.real Eᶜ ≤ (1+40/e)*(K*d.n^(-(J+6))) ∧ ∀ ω ∈ E, good (N ω) ∧
        ∀ o ∈ bulk d.n d.H ρ, origin o = z → R o ω) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ (6*((1+40/e)*K))*d.n^(-J) ∧
      ∀ ω ∈ E, good (N ω) ∧ ∀ o ∈ bulk d.n d.H ρ, R o ω := by
  have H := across_origins (P := P) (J := J) (R := R) hd hz
    (show 0 ≤ (1+40/e)*K by positivity)
  obtain ⟨G,hm,hp,hg⟩ := H (fun z hz => by
    obtain ⟨E,hE,hE',h'⟩ := h z hz
    rw [mul_assoc (1+40/e)]
    exact ⟨E,hE,hE',fun ω hω => (h' ω hω).2⟩)
  let B := {ω | ¬good (N ω)}
  have hn : P B = 0 := ae_iff.mp (depth_and_good hN).2
  refine ⟨G ∩ (toMeasurable P B)ᶜ,hm.inter (measurableSet_toMeasurable _ _).compl,?_,
    fun ω hω => ⟨by by_contra ho;exact hω.2 (subset_toMeasurable P B ho),hg ω hω.1⟩⟩
  rw [compl_inter,compl_compl]
  refine (measureReal_union_le _ _).trans ?_
  have hz' : P.real (toMeasurable P B) = 0 := by rw [measureReal_def,measure_toMeasurable,hn];simp
  rwa [hz',add_zero]

end TetrominoDeposition.Sh.Upright.Refill
