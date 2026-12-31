/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Adapted from Sh.PositiveCuts.Retain (SQ2). Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofScales
public import TetrominoDeposition.Sh.UprightPositiveCutsProofEvent
public import TetrominoDeposition.Sh.UprightPositiveCutsProofDiscard

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {g : ℝ → ℝ} {S : Scales} {C b b₀ c ρ ζ : ℝ}

lemma relax {A B n x y : ℝ} (hn : 1 ≤ n) (ha : 0 ≤ A) (hb : A ≤ B) (he : y ≤ x) :
    A*n^(-x) ≤ B*n^(-y) := by
  have hn' := zero_lt_one.trans_le hn
  exact mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg he))
    (by positivity) (ha.trans hb)

lemma retain (paths : UprightPaths.{u}) (hs : S.Physical g) (hl : PriceUnits)
    (hw : GradientBound.{u} S 4 (1/4) C b) (hm : MassBound.{u} S 4 (1/4) b)
    (hc : 0 < c) (hd : FreeDiameter.{u} S c) (hb : 0 < b) (hb' : b < b₀)
    (hr : 0 < ρ) (hρ : ρ < min (1/2) (2*c/3)) (hz : 0 < ζ) (hz' : ζ ≤ ρ) :
    ∃ K δ n₀ : ℝ, 0 < K ∧ 0 < δ ∧ 1 ≤ n₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ d : Data, n₀ ≤ d.n → Regime S ρ ζ d →
          ∃ E, Retain S ρ b₀ P N d K δ E := by
  obtain ⟨A,k,ha,_,hE⟩ := event hc hd hw
  obtain ⟨hρ',hρ''⟩ := lt_min_iff.mp hρ
  obtain ⟨q,hq,B,j,hB,_,hD⟩ := discard (C := C) hl hm hr
    ⟨hz,hz'.trans_lt hρ'⟩ hc ha
  let e := min (S.a/4) (c-ζ-ρ/2)
  have he : 0 < e := lt_min (by linarith [hs.a_pos]) (by linarith)
  have he' : e < S.a/2 := (min_le_left _ _).trans_lt (by linarith [hs.a_pos])
  have hscale := small_scales hs hc (hb.trans hb') he he' (min_le_right _ _) hr hρ'
  obtain ⟨m,hlim⟩ := eventually_atTop.1
    ((allowed_sites hs).and (hscale.and (gap_cap hb hb')))
  let K := max A (max B 2)
  let δ := min c (min q e)
  have hA' : A ≤ K := le_max_left _ _
  have hB' : B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK : 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hc' : δ ≤ c := min_le_left _ _
  have hq' : δ ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have he'' : δ ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨K,δ,max 1 (max m (max k j)),by linarith,by unfold δ; positivity,le_max_left _ _,?_⟩
  intro Ω _ P _ N hN d hn hreg
  simp only [max_le_iff] at hn
  obtain ⟨h1,h₀,hk,hj⟩ := hn
  obtain ⟨hsi,hbs,hgap⟩ := hlim _ h₀
  obtain ⟨E,he₁,he₂,hgood⟩ := hE d hk hreg.1 Ω P N hN (hsi d rfl hreg.1)
  have hdisc := hD d hj hreg.1 Ω P N hN hreg E he₁ he₂ (fun ω ho => (hgood ω ho).1)
  refine ⟨E,he₁,he₂.trans (relax h1 ha.le hA' hc'),
    hdisc.trans (ENNReal.ofReal_le_ofReal (relax h1 hB.le hB' hq')),?_⟩
  intro ω ho
  obtain ⟨hw',hclose⟩ := hgood ω ho
  refine ⟨hw'.valid,?_⟩
  intro o _ hquiet hpos
  obtain ⟨hcap,hbw⟩ := hbs d rfl hreg
  refine small_of_close paths hw' hquiet hpos hgap hcap hclose ?_
  intro i hi
  obtain ⟨hbi,hwi⟩ := hbw i hi
  have hp : 0 < radius i := by unfold radius; positivity
  have h₁ := relax h1 (show (0:ℝ) ≤ 2 by norm_num) hK he''
  have h₂ := relax h1 zero_le_one (show 1 ≤ K by linarith) he''
  rw [one_mul] at h₂
  exact ⟨hbi.trans (mul_le_mul_of_nonneg_right h₂ (hs.pos _ hp).le),
    hwi.trans (mul_le_mul_of_nonneg_right h₁ (hs.W_pos hp).le)⟩

end TetrominoDeposition.Sh.Upright.Refill.First
