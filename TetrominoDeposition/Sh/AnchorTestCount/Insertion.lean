/- Le Chen. Square A4. The exterior factor survives the insertion. Adapted from
Sh/CutMass/Packed/One.lean. -/
module

public import TetrominoDeposition.Sh.AnchorTestCount.Packing
public import TetrominoDeposition.Sh.AnchorTestCount.Moment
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

/-- The second stage uses exactly the same density and the same finite family. -/
def Exterior (d : Data) (S : Scales) (r : ℝ) (F : Finset Point) (f : Counts → ℝ≥0∞) : Prop :=
  Measurable f ∧ ∀ z ∈ F, ∀ b ≤ r/2, ∀ n m, good n → good m →
    Addition.Adds d.T z b (S.W r) n m → f n = f m

def compareWeighted (S : Scales) (d : Data) (v K D r : ℝ)
    (P : Measure Ω) (N : Ω → Counts) (z : Point) (U : Set Counts) : Prop :=
  ∀ p : ℕ, ∀ G G' : Point → Set Counts, (∀ w, MeasurableSet (G' w)) →
    (∀ w, G w ⊆ G' w) → G z ⊆ U → ∀ F : Finset Point,
      (∀ w ∈ F, Inside d r w) → Loose S r F → z ∈ F → (∀ w, MeasurableSet (G w)) →
      ∀ f, Exterior d S r F f →
       let E := marked S d v K r G
       let E' := marked S d v (D+6*K) r G'
       (∫⁻ ω, charge F E p 0 (E z) (N ω) ∂P.withDensity (f ∘ N)) ≤
         (2*ENNReal.ofReal D) *
           ∫⁻ ω, charge F E' p (meshCapacity K) (finalSet S d K r z) (N ω) ∂P.withDensity (f ∘ N)

lemma oneWeighted (hn : Clocks P N) (hr : 0 < r) (hB : 0 < S.B r) (hw : 2 ≤ S.W r)
    (hK : 10 ≤ K) (hD : 1 ≤ D) (hz : Inside d r z)
    (hb : b ≤ r/2) (hh : 200*(K*S.B r) ≤ h) (hl : h ≤ L) (hL : L ≤ D*S.B r)
    (h₀ : Addition.Experiment d.T z v r (S.W r) (100*(K*S.B r)) b h L D ξ P N) :
    ∃ U : Set Counts, MeasurableSet U ∧
      P.real {ω | clip d.T z r (S.W r) (N ω) ∉ U} ≤ ξ ∧ compareWeighted S d v K D r P N z U := by
  obtain ⟨U,hU,hfail,Y,mY,ν,hν,add,hadd,ho,hd,E,hE,hs,hc⟩ := h₀
  let out := fun w : Ω × Y => N w.1 + add (clip d.T z r (S.W r) (N w.1),w.2)
  have hm : Measurable out := (hn.1.comp measurable_fst).add
    (hadd.comp (((clip_meas _ _ _ _).comp (hn.1.comp measurable_fst)).prodMk measurable_snd))
  refine ⟨U,hU,hfail,?_⟩
  intro p G G' hG' hsub hu F hins hF hzF hG f hf
  let J := marked S d v K r G
  let J' := marked S d v (D+6*K) r G'
  let O := finalSet S d K r z
  have h₁ : Measurable (fun ω => charge F J p 0 (J z) (N ω)) :=
    (charge_meas F (marked_meas _ _ _ _ _ hG) _ _ (marked_meas _ _ _ _ _ hG z)).comp hn.1
  have h₂ : Measurable (charge F J' p (meshCapacity K) O) :=
    charge_meas F (marked_meas _ _ _ _ _ hG') _ _ (finalSet_meas _ _ _ _ _)
  have h₃ : Measurable (fun ω => charge F J' p (meshCapacity K) O (N ω)) := h₂.comp hn.1
  dsimp only
  rw [lintegral_withDensity_eq_lintegral_mul P (hf.1.comp hn.1) h₁,
    lintegral_withDensity_eq_lintegral_mul P (hf.1.comp hn.1) h₃]
  refine compare (G := (clip d.T z r (S.W r)) ⁻¹' U) (f := f * charge F J p 0 (J z))
    (g := f * charge F J' p (meshCapacity K) O) hn.1 hm (zero_le_one.trans hD) hd
    (hf.1.mul h₂) hE ?_ hs ?_
  · intro n h
    rw [Pi.mul_apply,charge,Set.indicator_of_notMem (fun he : n ∈ J z => h (hu he.2)),mul_zero]
  · filter_upwards [ho,hc] with w ha hctrl
    intro h₁ _
    by_cases he : N w.1 ∈ J z
    · obtain ⟨hgood,hgood',had⟩ := ha
      have C : Change S d (N w.1) (out w) v K r b h L z :=
        ⟨hgood,hgood',hr,hz,hb,hw,hK,mul_pos (by linarith) hB,hh,hl,had,hctrl h₁⟩
      obtain ⟨ht,hm'⟩ := meshChanged C hD hL hB hF hins hsub he
      rw [Pi.mul_apply,Pi.mul_apply,hf.2 z hzF b hb _ _ hgood hgood' had]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      unfold charge
      rw [Set.indicator_of_mem he,Set.indicator_of_mem ht,Nat.cast_zero,add_zero]
      exact pow_le_pow_left₀ bot_le hm' _
    · rw [Pi.mul_apply,charge,Set.indicator_of_notMem he,mul_zero]
      exact bot_le

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
