/-
Le Chen. Exponential control of the first successful division for every old age. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.ReversalPieces
public import TetrominoDeposition.Ages.CommonScale
public import TetrominoDeposition.Ages.BandCurvature
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T r z γ M L θ cap H k K B P : ℝ} {N : ℕ} {x y : ℤ} {ω : Ω}

def CommonBound (X : Diagram Ω) (u T c H : ℝ) (N : ℕ) : Prop :=
  ∀ z : ℝ, 0 ≤ z → ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ T^((1:ℝ)/4) →
    X.law.real (X.reversal z T u (j*H) N)ᶜ ≤ 4*Real.exp (-c*j)

lemma common_bound {α : unitInterval} (hi : AgeInput.{v} α a γ)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hcap : cap ∈ Ioo (0:ℝ) a)
    (hc : 0 < k) (hK : 0 < K) (hθ : θ ∈ Ioo (0:ℝ) (1/4)) (hL : 1 ≤ L) :
    ∃ b H : ℝ, 0 < b ∧ 0 < H ∧ ∀ᶠ T : ℝ in atTop, AtFraction.{v} α fun X =>
      ∀ u : ℝ, |u| ≤ a → X.OneHorizon k K u θ cap T → X.Multiplier L u θ cap T →
      ∃ N : ℕ, 1 ≤ N ∧ k/8*X.width u θ cap T ≤ N ∧ (N:ℝ) ≤ k/4*X.width u θ cap T ∧
        X.CommonBound u T b (H*X.envelope u θ T) N := by
  obtain ⟨δ,hδ,hcur⟩ := band_curvature hi ha.1 hcap
  obtain ⟨b,H,hb,hH,hp⟩ := reversal_pieces.{v} hc hK
  obtain ⟨h,c,C,_,hC,hs⟩ := hi.1
  obtain ⟨M,_,_,_,hv⟩ := hi.2
  refine ⟨b,H*L,hb,mul_pos hH (zero_lt_one.trans_le hL),?_⟩
  filter_upwards [common_scale.{v} hC hL hcap.1 (by linarith only [hcap.2,ha.2])
    hδ hc hθ a c γ M, eventually_ge_atTop (1:ℝ)] with T hT ht
  intro Ω _ X hx u hu ho hm
  obtain ⟨hk,_,hs'⟩ := hs Ω X hx
  obtain ⟨n,hn,hpl,_⟩ := hm
  have had : X.Admissible u θ cap T (2^n) := hn.1
  obtain ⟨N,hN,hl,hu',hd⟩ := hT hs' (hv Ω X hx).2.1 hu (hcur Ω X hx u hu) had.1 hpl
  refine ⟨N,hN,hl,hu',?_⟩
  intro z hz j hj hjq
  obtain ⟨hdiv,hcut,hjN,hD⟩ := hd j hj hjq
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hr : T/(j:ℝ) ∈ Icc 1 T := ⟨hdiv,div_le_self (zero_le_one.trans ht) hj'⟩
  have hh := ho _ had.1 _ hr
  have ht' := (hh.2.2.2.2.2 had).2.1 hcut
  have hpos := budget_pos (θ:=θ) hs' hu had.1 hr
  have hw : 0 < X.localWidth u θ cap T (2^n) (T/j) := div_pos hpos hh.1
  have he := hp h hk (zero_le_one.trans hdiv) hz hpos hw ht' j N hjN
  rw [mul_div_cancel₀ _ (zero_lt_one.trans_le hj').ne'] at he
  refine le_trans (measureReal_mono (compl_subset_compl.mpr
    (X.reversal_mono z T u N ?_))) he
  rw [mul_assoc H L]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hH.le) (Nat.cast_nonneg _)

end Diagram

end TetrominoDeposition.Ages
