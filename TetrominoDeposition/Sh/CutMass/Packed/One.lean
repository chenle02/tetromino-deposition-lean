/- Le Chen. A4. At a single centre choose the local test before choosing the finite family. Use a different seed space at each centre. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Marked
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (clip)
open Shells.Variables (radius)
open scoped ENNReal NNReal
open ProbabilityTheory

variable {n m : Counts} {T : Time} {d : Data} {z w : Point} {v K D W b h L r ξ : ℝ}
  {S : Scales} {F : Finset Point} {p : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

def compareAt (S : Scales) (d : Data) (v K D r : ℝ)
    (P : Measure Ω) (N : Ω → Counts) (z : Point) (U : Set Counts) : Prop :=
  ∀ p : ℕ, ∀ G G' : Point → Set Counts, (∀ w, MeasurableSet (G' w)) →
    (∀ w, G w ⊆ G' w) → G z ⊆ U → ∀ F : Finset Point,
      (∀ w ∈ F, Inside d r w) → Spaced S r F →
       let E := marked S d v K r G
       let E' := marked S d v (D+6*K) r G'
       (∫⁻ ω, charge F E p 0 (E z) (N ω) ∂P) ≤
         (2*ENNReal.ofReal D) *
           ∫⁻ ω, charge F E' p (capacity K) (finalSet S d K r z) (N ω) ∂P

lemma one (hn : Clocks P N) (hr : 0 < r) (hB : 0 < S.B r) (hw : 2 ≤ S.W r)
    (hK : 10 ≤ K) (hD : 1 ≤ D) (hz : Inside d r z)
    (hb : b ≤ r/2) (hh : 200*(K*S.B r) ≤ h) (hl : h ≤ L) (hL : L ≤ D*S.B r)
    (h₀ : Addition.Experiment d.T z v r (S.W r) (100*(K*S.B r)) b h L D ξ P N) :
    ∃ U : Set Counts, MeasurableSet U ∧
      P.real {ω | clip d.T z r (S.W r) (N ω) ∉ U} ≤ ξ ∧ compareAt S d v K D r P N z U := by
  obtain ⟨U,hU,hfail,Y,mY,ν,hν,add,hadd,ho,hd,E,hE,hs,hc⟩ := h₀
  let out := fun w : Ω × Y => N w.1 + add (clip d.T z r (S.W r) (N w.1),w.2)
  have hm : Measurable out := (hn.1.comp measurable_fst).add
    (hadd.comp (((clip_meas _ _ _ _).comp (hn.1.comp measurable_fst)).prodMk measurable_snd))
  refine ⟨U,hU,hfail,?_⟩
  intro p G G' hG' hsub hu F hf hF
  let J := marked S d v K r G
  let J' := marked S d v (D+6*K) r G'
  let O := finalSet S d K r z
  refine compare (G := (clip d.T z r (S.W r)) ⁻¹' U) (f := charge F J p 0 (J z))
    (g := charge F J' p (capacity K) O) hn.1 hm (zero_le_one.trans hD) hd
    (charge_meas F (marked_meas _ _ _ _ _ hG') _ _ (finalSet_meas _ _ _ _ _)) hE ?_ hs ?_
  · exact fun n h => Set.indicator_of_notMem (fun he : n ∈ J z => h (hu he.2)) _
  · filter_upwards [ho,hc] with w ha hctrl
    intro h₁ _
    by_cases he : N w.1 ∈ J z
    · obtain ⟨hgood,hgood',had⟩ := ha
      have C : Change S d (N w.1) (out w) v K r b h L z :=
        ⟨hgood,hgood',hr,hz,hb,hw,hK,mul_pos (by linarith) hB,hh,hl,had,hctrl h₁⟩
      obtain ⟨ht,hm'⟩ := changed C hD hL hB hF hf hsub he
      unfold charge
      rw [Set.indicator_of_mem he,Set.indicator_of_mem ht,Nat.cast_zero,add_zero]
      exact pow_le_pow_left₀ bot_le hm' _
    · unfold charge
      rw [Set.indicator_of_notMem he]
      exact bot_le

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
