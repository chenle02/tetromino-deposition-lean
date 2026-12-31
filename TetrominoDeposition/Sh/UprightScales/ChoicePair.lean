/-
Le Chen. I4a, following SQ1 Q4c. Signed choices from reflected extrema, Chapter 20. The
constants are adapted from Ages/ChoiceConstants. Adapted from Sh/Scales/ChoicePair.lean for
the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.ChoiceReflection
public import TetrominoDeposition.Sh.UprightScales.ChoiceSeparation
public import TetrominoDeposition.Sh.UprightScales.ChoiceTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales.Control

open Graphical Cell

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open TetrominoDeposition.Sh.UprightScales.Path (Diagram)
open Ages.Diagram (choiceCost choiceRate choiceRate_pos)

variable {D l C c η L k K M J : ℝ} {r : Time}

lemma pair_near {X : Diagram Ω} {x : ℤ} {ω : Ω}
    (hx : ∃ q, X.HasScore 0 r 0 x 0 ω q ∧ X.score 0 r 0 0 ω - M*D ≤ q) :
    near r (M*D) (X.N ω) x := by
  obtain ⟨_,⟨a,ha,rfl⟩,hb⟩ := hx
  rw [X.score_zero,Path.Diagram.physical,Real.toNNReal_coe,zero_mul,add_zero] at hb
  refine ⟨a,?_,sub_le_iff_le_add.mp hb⟩
  simpa only [Path.Diagram.slabWeight,X.slab_zero,Path.Diagram.physical,Real.toNNReal_coe,
    initialWindow] using ha

lemma edge_gap {X : Diagram Ω} {U V : Ω → ℤ}
    (hl : ∀ᵐ ω ∂X.law, edge false (near r (M*D) (X.N ω)) (U ω))
    (hr : ∀ᵐ ω ∂X.law, edge true (near r (M*D) (X.N ω)) (V ω))
    (hu : Integrable (fun ω => (U ω : ℝ)) X.law) (hv : Integrable (fun ω => (V ω : ℝ)) X.law)
    (hb : η/4 ≤ X.law.real (X.pairEvent (1/(4*L)) M 0 r D (D/l))) (hL : 0 < L)
    (hw : 0 < D/l) (hk : k ≤ η/8*(1/(4*L))) :
    2*(k*(D/l)) ≤ (∫ ω, (V ω : ℝ) ∂X.law) - ∫ ω, (U ω : ℝ) ∂X.law := by
  let f := fun ω => (V ω : ℝ) - U ω
  have hn : 0 ≤ᵐ[X.law] f := by
    filter_upwards [hl,hr] with ω h g
    exact sub_nonneg.mpr (Int.cast_le.mpr (g.2 _ h.1))
  have he : η/4 ≤ X.law.real {ω | 1/(4*L)*(D/l) ≤ f ω} := by
    refine hb.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [hl,hr] with ω h g hω
    obtain ⟨x,y,hxy,_,hx,hy,_⟩ := hω
    have h₁ : U ω ≤ x := h.2 x (pair_near hx)
    have h₂ : y ≤ V ω := g.2 y (pair_near hy)
    exact hxy.trans (sub_le_sub (Int.cast_le.mpr h₂) (Int.cast_le.mpr h₁))
  rw [← integral_sub hv hu]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg hn (hv.sub hu) (1/(4*L)*(D/l)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (mul_nonneg (by positivity) hw.le))
  linarith only [mul_le_mul_of_nonneg_right hk hw.le]

lemma choice_pair {g : ℝ → ℝ} {B : Time → ℝ} {ν : Measure (Profile ℝ)}
    (hi : Inputs.{u}) (_hm : Model.{u} g B ν) (ht : Tails.{u} (g 0) r D l C c)
    (hl : 0 < l) (hD : 0 < D) (hc : 0 < c) (hC : 0 < C) (hM : 1 ≤ M) (hL : 0 < L)
    (hk : 0 < k) (h₁ : k ≤ choiceRate c C (2*M)) (h₂ : choiceCost c C (2*M) ≤ K)
    (h₃ : k ≤ η/8*(1/(4*L)))
    (hp : ∀ {S : Type u} [MeasurableSpace S] (X : Diagram S),
      η/4 ≤ X.law.real (X.pairEvent (1/(4*L)) M 0 r D (D/l))) :
    Choice.{u} (g 0) r D (D/l) K k 1 ∧ Choice.{u} (g 0) r D (D/l) K k (-1) := by
  have hB := mul_nonneg (zero_le_one.trans hM) hD.le
  obtain ⟨a,ha,hx⟩ := extreme_reader r hB false
  obtain ⟨b,hb,hy⟩ := extreme_reader r hB true
  refine ⟨⟨b,hb,?_⟩,⟨a,ha,?_⟩⟩ <;>
    intro S ms Q hq N hn
  all_goals
    let X : Diagram S := ⟨Q,hq,N,hn⟩
    let U := fun ω => a (stop r (N ω))
    let V := fun ω => b (stop r (N ω))
    have hu : Measurable U := ha.comp ((stop_meas r).comp hn.1)
    have hv : Measurable V := hb.comp ((stop_meas r).comp hn.1)
    have e := hi.1.1.2 S Q N hn
    have hU := e.mono fun ω hω => hx _ hω.1 hω.2
    have hV := e.mono fun ω hω => hy _ hω.1 hω.2
    have h₄ := near_good hn ht hl hD hc hC hM (hU.mono fun _ h => h.1) hu hk h₁ h₂
    have h₅ := near_good hn ht hl hD hc hC hM (hV.mono fun _ h => h.1) hv hk h₁ h₂
    have he := edge_mean hi hn hu hv hU hV h₄.1 h₅.1
    have hg := edge_gap (X := X) (U := U) (V := V) hU hV h₄.1 h₅.1 (hp X) hL (div_pos hD hl) h₃
    change 2*(k*(D/l)) ≤ (∫ ω, (V ω : ℝ) ∂Q) - ∫ ω, (U ω : ℝ) ∂Q at hg
  · refine ⟨h₅.1,h₅.2.1,?_,h₅.2.2⟩
    change _ ≤ 1*(∫ ω, (V ω : ℝ) ∂Q)
    linarith only [he,hg]
  · refine ⟨h₄.1,h₄.2.1,?_,h₄.2.2⟩
    change _ ≤ -1*(∫ ω, (U ω : ℝ) ∂Q)
    linarith only [he,hg]

lemma choice_constants (hη : 0 < η) (hL : 1 ≤ L) (hc : 0 < c) (hC : 0 < C) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ k ≤ c ∧ C ≤ K ∧
      ∀ {g : ℝ → ℝ} {B : Time → ℝ} {ν : Measure (Profile ℝ)} {r : Time} {D l J : ℝ},
      Inputs.{u} → Model.{u} g B ν → Tails.{u} (g 0) r D l C c →
      0 < l → 0 < D → 1 ≤ D/l → 1 ≤ J →
      (∀ {S : Type u} [MeasurableSpace S] (X : Diagram S),
        η/2 < X.law.real {ω | J*D/2 < X.tiltGain 0 r (L*l) ω}) →
      Choice.{u} (g 0) r D (D/l) K k 1 ∧ Choice.{u} (g 0) r D (D/l) K k (-1) := by
  have hl := zero_lt_one.trans_le hL
  let t := max 1 (96*C/η/c)
  have ht : 1 ≤ t := le_max_left _ _
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have ht₀ : 96*C ≤ η * (c*t) := by
    have he := (div_le_iff₀ hc).mp (show 96*C/η/c ≤ t from le_max_right _ _)
    linarith only [(div_le_iff₀ hη).mp he]
  have hexp : 6*C*Real.exp (-c*t) ≤ η/16 := by
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [ht₀,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c*t)) hη.le,hη]
  let R := 6*(4*t)+3
  let M := max (L*R) (L*R/(η/16))
  have h₁ : L*R ≤ M := le_max_left _ _
  have h₂ : L*R ≤ M*(η/16) := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have hM : 1 ≤ M := (one_le_mul_of_one_le_of_one_le hL
    (show 1 ≤ R by unfold R; linarith only [ht])).trans h₁
  have hM' : 1 ≤ 2*M := by linarith only [hM]
  let k := min c (min (choiceRate c C (2*M)) (η/8 * (1/(4*L))))
  let K := max C (choiceCost c C (2*M))
  have hk : 0 < k := lt_min hc (lt_min (choiceRate_pos hc C hM') (by positivity))
  have hK : C ≤ K := le_max_left _ _
  refine ⟨k,K,hk,hC.trans_le hK,min_le_left _ _,hK,?_⟩
  intro g B ν r D l J hi hm htls hℓ hD hw hJ hg
  refine choice_pair hi hm htls hℓ hD hc hC hM hl hk
    ((min_le_right _ _).trans (min_le_left _ _)) (le_max_right _ _)
    ((min_le_right _ _).trans (min_le_right _ _)) ?_
  intro S ms X
  exact Path.Diagram.pair_probability hi (X.kernel hi) (X.end_of_tails hm hℓ hD htls)
    hℓ r.val_nonneg hD hw hL hJ ht hexp h₁ h₂ (hg X)

end TetrominoDeposition.Sh.UprightScales.Control
