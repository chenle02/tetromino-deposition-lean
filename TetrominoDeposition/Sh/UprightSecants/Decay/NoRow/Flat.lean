/-
Le Chen. I4b, following SQ1 Q5d(c). Box scores and flat deficits. Adapted from this
project’s Ages modules, FlatJoinMean, FlatFluct, GapBoxExpLaw, GapBoxExpTail, GapFlatMoment,
GapFlatNegative, GapPenaltyDef, GapFlatUpper, GapFlatDeficit. Adapted from
Sh/Decay/NoRow/Flat.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Winner
public import TetrominoDeposition.Ages.GapFlatPart
public import TetrominoDeposition.Ages.TransferLayers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

open Ages.Diagram (gap_part transfer_sup_integrable tail_moments tailMomentConstant
  tailMomentConstant_pos)

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

variable {p : ℝ}
lemma Sees.score_reader {Y : Ω → AnchorField} {a : ℝ} (hs : X.Sees Y a p)
    (_hk : X.KernelInput) (_ha : 0 ≤ a) (_hp : 0 ≤ p) (u : ℝ) (i : ℤ) :
    ∃ g : AnchorField → ℝ, Measurable g ∧ ∀ᵐ ω ∂X.law, X.score a p u i ω = g (Y ω) := by
  obtain ⟨w,hw⟩ := hs
  refine ⟨_,output_meas i w u,Eventually.of_forall fun ω => ?_⟩
  rw [hw]
  rfl

def GapSetup.scale (G : X.GapSetup ν cap) := max 1 G.K
lemma GapSetup.hscale (G : X.GapSetup ν cap) : 0 < G.scale := lt_max_of_lt_left one_pos

lemma flat_shortfall_integrable (X : Diagram Ω) (h : LineInput.{v}) (p : ℝ) :
    Integrable (X.shortfall 0 p) X.law :=
  ((integrable_const (p*X.speed 0)).sub (X.score_integrable h 0 p 0 0)).pos_part

lemma flat_fluct_level (h : LineInput.{v}) {b d : ℝ} (hd : 0 ≤ d) (hb : X.mean p 0 ≤ b+d) :
    X.fluct p 0 ≤ 2*(∫ ω, max (b-X.score 0 p 0 0 ω) 0 ∂X.law) + 2*d := by
  have hi := X.score_integrable h 0 p 0 0
  have hc : Integrable (fun ω => X.score 0 p 0 0 ω-X.mean p 0) X.law :=
    hi.sub (integrable_const _)
  have hz : (∫ ω, X.score 0 p 0 0 ω-X.mean p 0 ∂X.law) = 0 := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_self _
  have ht : Integrable (fun ω => 2*max (b-X.score 0 p 0 0 ω) 0) X.law :=
    ((integrable_const b).sub hi).pos_part.const_mul 2
  have he : X.fluct p 0 ≤ ∫ ω, 2*max (b-X.score 0 p 0 0 ω) 0 +
      (X.score 0 p 0 0 ω-X.mean p 0) + 2*d ∂X.law := by
    refine integral_mono hc.abs ((ht.add hc).add (integrable_const _)) ?_
    intro ω
    apply abs_le.mpr
    constructor
    · linarith only [hb,le_max_left (b-X.score 0 p 0 0 ω) 0]
    · linarith only [hd,le_max_right (b-X.score 0 p 0 0 ω) 0]
  have ha : Integrable (fun ω => 2*max (b-X.score 0 p 0 0 ω) 0 +
      (X.score 0 p 0 0 ω-X.mean p 0)) X.law := ht.add hc
  rwa [integral_add ha (integrable_const _),integral_add ht hc,hz,add_zero,
    integral_const_mul,integral_const,probReal_univ,one_smul] at he

lemma flat_fluct_short (h : LineInput.{v}) (hb : X.mean p 0 ≤ p*X.speed 0) :
    X.fluct p 0 ≤ 2*(∫ ω, X.shortfall 0 p ω ∂X.law) := by
  simpa only [shortfall,mul_zero,add_zero] using
    flat_fluct_level h (le_refl 0) (hb.trans_eq (add_zero _).symm)

lemma mean_bound (X : Diagram Ω) (h : LineInput.{v}) (hp : 0 ≤ p) :
    X.mean p 0 ≤ p*X.speed 0 := by
  obtain ⟨g,hg⟩ := UprightScales.speed_laws h.2.1
  obtain ⟨he,_,hu,_⟩ := hg Ω X.law X.N X.clocks
  have hm := hu (X.physical p) 0
  rw [X.physical_real hp,← he] at hm
  rw [mean,X.score_zero]
  exact hm

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

def boxMax (X : Diagram Ω) (a t : ℝ) (F : Finset ℤ) (hF : F.Nonempty) (ω : Ω) :=
  F.sup' hF (fun i => X.score a t 0 i ω)

namespace GapSetup

variable (G : X.GapSetup ν cap)

include G in
lemma box_max_law (a t : ℝ) (F : Finset ℤ) (hF : F.Nonempty) :
    IdentDistrib (X.boxMax a t F hF) (X.boxMax 0 t F hF) X.law X.law := by
  let f (i : ℤ) (z : ℝ → ℝ → ℤ → ℝ) := z t 0 i
  have hm := Finset.measurable_sup' hF (f := f) (fun _ _ => measurable_id.eval.eval.eval)
  unfold boxMax
  simpa only [comp_def,Finset.sup'_apply,f,add_zero] using
    (X.score_field_law G.line a 0).comp hm

include G in
lemma box_max_integrable (a t : ℝ) (F : Finset ℤ) (hF : F.Nonempty) :
    Integrable (X.boxMax a t F hF) X.law :=
  transfer_sup_integrable (X.score_integrable G.line a t 0) F hF

include G in
lemma box_reader {a t : ℝ} {Y : Ω → AnchorField} (hs : X.Sees Y a t)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (F : Finset ℤ) (hF : F.Nonempty) :
    ∃ f : AnchorField → ℝ, Measurable f ∧ X.boxMax a t F hF =ᵐ[X.law] f ∘ Y := by
  choose g hg he using hs.score_reader G.kernel ha ht 0
  refine ⟨F.sup' hF g,Finset.measurable_sup' hF fun i _ => hg i,?_⟩
  have he' : ∀ᵐ ω ∂X.law, ∀ i, X.score a t 0 i ω = g i (Y ω) := ae_all_iff.mpr he
  filter_upwards [he'] with ω hh
  simp only [comp_apply,Finset.sup'_apply,boxMax,hh]

end GapSetup

end

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap t : ℝ} (G : X.GapSetup ν cap)

lemma box_max_tail (ht : 1 ≤ t) (F : Finset ℤ) (hF : F.Nonempty)
    (hw : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ X.width t) (z : ℝ) (hz : 1 ≤ z) :
    X.law.real {ω | z < |(X.boxMax 0 t F hF ω - t*X.speed 0)/
      (G.scale*X.height t)|} ≤ 2*G.K*Real.exp (-G.k*z) := by
  have htail := G.tails ht
  have hl := G.H_pos ht
  have hd : X.height t ≤ G.scale * X.height t :=
    le_mul_of_one_le_left (G.B_pos ht).le (le_max_left _ _)
  let y := F.max' hF
  have hy : y ∈ F := F.max'_mem hF
  have ht₀ := zero_le_one.trans ht
  have hn := winner_shortfall G.line htail ht₀ hz y
  have hp := (htail z hz).1 (↑F) (fun i hi j hj =>
    abs_sub_le_iff.mpr ⟨hw i hi j hj,hw j hj i hi⟩)
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add hn hp).trans_eq (by ring)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [G.kernel.1] with ω hω h
  have hB := mul_pos G.hscale (G.B_pos ht)
  rw [abs_div,abs_of_pos hB,lt_div_iff₀ hB] at h
  have hs := (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hz)).trans_lt h
  rcases lt_abs.mp hs with hs | hs
  · right
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hF (fun i => X.score 0 t 0 i ω)
    obtain ⟨x,hx⟩ := score_winner hω.1 hω.2 0 t 0 i
    unfold boxMax at hs
    rw [he] at hs
    exact ⟨i,hi,x,_,hx,hs.trans_le (le_add_of_nonneg_right (by positivity))⟩
  · left
    have hu : X.score 0 t 0 y ω ≤ X.boxMax 0 t F hF ω :=
      Finset.le_sup' (fun i => X.score 0 t 0 i ω) hy
    rw [neg_sub] at hs
    exact hs.trans_le (sub_le_sub le_rfl hu)

end GapSetup

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

def flat (n : ℕ) (ω : Ω) := X.score 0 (Y.time n) 0 0 ω - Y.time n*X.speed 0

include G in
lemma flat_integrable (n : ℕ) : Integrable (Y.flat n) X.law :=
  (X.score_integrable G.line 0 _ 0 0).sub (integrable_const _)

include G in
lemma flat_second :
    ∃ C : ℝ, 0 < C ∧ ∀ n, Integrable (fun ω => Y.flat n ω ^ 2) X.law ∧
      (∫ ω, Y.flat n ω ^ 2 ∂X.law) ≤ (C*Y.B n)^2 := by
  refine ⟨tailMomentConstant G.k (2*G.K)*G.scale,
    mul_pos (tailMomentConstant_pos _ _) G.hscale,?_⟩
  intro n
  have hB := mul_pos G.hscale (G.B_pos (Y.one n))
  have ht (z : ℝ) (hz : 1 ≤ z) :
      X.law.real {ω | z*(G.scale*Y.B n) < |Y.flat n ω|} ≤ 2*G.K*Real.exp (-G.k*z) := by
    have h := G.box_max_tail (Y.one n) {0} (Finset.singleton_nonempty _)
      (by
        intro i hi j hj
        rw [Finset.mem_singleton.mp hi,Finset.mem_singleton.mp hj,sub_self]
        exact (G.W_pos (Y.one n)).le) z hz
    simpa only [boxMax,Finset.sup'_singleton,flat,abs_div,abs_of_pos hB,lt_div_iff₀ hB] using h
  obtain ⟨_,hi,_,hu⟩ := tail_moments (Y.flat_integrable G n).abs.aemeasurable
    (Eventually.of_forall fun _ => abs_nonneg _) G.hk hB ht
  rw [mul_assoc _ G.scale]
  simpa only [sq_abs] using And.intro hi hu

end GapRow

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma short_large (n : ℕ) (hb : 2 ≤ Y.B n) :
    Y.B n/4 ≤ ∫ ω, X.shortfall 0 (Y.time n) ω ∂X.law := by
  have hs := flat_fluct_short G.line (X.mean_bound G.line (zero_le_one.trans (Y.one n)))
  have hr : Y.B n = 1 + X.fluct (Y.time n) 0 := Y.record n
  linarith only [hr,hb,hs]

include G in
lemma flat_negative :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      d ≤ X.law.real {ω | X.score 0 (Y.time n) 0 0 ω < Y.time n*X.speed 0 - (1/8)*Y.B n} := by
  obtain ⟨C,hC,hu⟩ := Y.flat_second G
  refine ⟨4*(1/(112*C))^2,by positivity,?_⟩
  filter_upwards [(Y.B_grow G).eventually (eventually_ge_atTop 2)] with n hn
  refine le_of_not_gt fun h => ?_
  have hi : Integrable (fun ω => (-Y.flat n ω)^2) X.law := by
    simpa only [neg_sq] using (hu n).1
  have he : (∫ ω, (-Y.flat n ω)^2 ∂X.law) ≤ (C*Y.B n)^2 := by
    simpa only [neg_sq] using (hu n).2
  have hp : X.law.real {ω | (1/8)*Y.B n < -Y.flat n ω} ≤ 4*(1/(112*C))^2 := by
    refine le_trans (measureReal_mono ?_) h.le
    intro ω hω
    change (1/8)*Y.B n < -(X.score 0 (Y.time n) 0 0 ω - Y.time n*X.speed 0) at hω
    rw [neg_sub] at hω
    exact lt_sub_comm.mp hω
  have h₁ := gap_part hC (G.B_pos (Y.one n)) (Y.flat_integrable G n).neg hi he hp
  simp only [Pi.neg_apply,flat,neg_sub] at h₁
  have h₂ := Y.short_large G n hn
  unfold shortfall at h₂
  linarith only [h₁,h₂,hn]

end GapRow

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

def Penalty (β : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n in atTop, ∀ a : ℝ, 0 ≤ a →
      X.law.real {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ A*Y.W n ∧ |(y:ℝ)| ≤ A*Y.W n ∧
        ∃ q, X.HasScore a (Y.time n) 0 x y ω q ∧
          Y.time n*X.speed 0 + ε*Y.B n - β*Y.H n*|(x:ℝ)-y| < q} ≤ δ

end GapRow

end

section

namespace GapRow

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap δ : ℝ}

lemma flat_upper (Y : X.GapRow ν cap) (G : X.GapSetup ν cap) {β : ℝ}
    (hb : 0 < β) (hp : Y.Penalty β) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, X.law.real {ω | (1/8)*Y.B n < Y.flat n ω} ≤ δ := by
  let z := max 1 (G.D/(δ/2)/G.d)
  have hz : 1 ≤ z := le_max_left _ _
  have he : G.D*Real.exp (-G.d*z) ≤ δ/2 := by
    have hu : G.D/(δ/2) ≤ G.d*z := (div_le_iff₀' G.hd).mp (le_max_right _ _)
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    exact (div_le_iff₀' (half_pos hδ)).mp
      (hu.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  let A := max 1 (G.D*z)
  have hA : 1 ≤ A := le_max_left _ _
  filter_upwards [hp A hA (1/8) (by norm_num) _ (half_pos hδ)] with n hn
  obtain ⟨Z,_,hw,_,ht⟩ := G.pin_winner (Y.one n)
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add ((ht z hz).trans he) (hn 0 le_rfl)).trans_eq (add_halves δ)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hw] with ω hω hflat
  refine or_iff_not_imp_left.mpr fun h => ?_
  have hW : 0 < Y.W n := G.W_pos (Y.one n)
  have hx : |(Z ω:ℝ)| ≤ A*Y.W n :=
    (le_of_not_gt h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW.le)
  refine ⟨Z ω,0,hx,?_,_,hω,?_⟩
  · rw [Int.cast_zero,abs_zero]
    exact (abs_nonneg _).trans hx
  · have hH : 0 < Y.H n := G.H_pos (Y.one n)
    exact (sub_le_self _ (mul_nonneg (mul_pos hb hH).le (abs_nonneg _))).trans_lt
      ((add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hflat))

end GapRow

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {ν : Measure (Profile ℝ)} {cap t s b W H D δ ε A B : ℝ}
  {i j n J N : ℕ} {T : ℕ → ℝ}

namespace GapRow

variable (Y : X.GapRow ν cap) (G : X.GapSetup ν cap)

include G in
lemma flat_mean (n : ℕ) :
    (∫ ω, max (Y.flat n ω) 0 ∂X.law) =
      X.mean (Y.time n) 0 - Y.time n*X.speed 0 +
      ∫ ω, X.shortfall 0 (Y.time n) ω ∂X.law := by
  have he : (fun ω => max (Y.flat n ω) 0) =
      (fun ω => Y.flat n ω + X.shortfall 0 (Y.time n) ω) := by
    funext ω
    unfold flat shortfall
    rw [add_max,add_zero,sub_add_sub_cancel,sub_self,max_comm]
  rw [he,integral_add (Y.flat_integrable G n) (X.flat_shortfall_integrable G.line _)]
  unfold flat
  rw [integral_sub (X.score_integrable G.line _ _ _ _) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  rfl

include G in
lemma flat_deficit {β : ℝ} (hb : 0 < β) (hp : Y.Penalty β) :
    ∀ᶠ n in atTop, X.mean (Y.time n) 0 ≤ Y.time n*X.speed 0 - (1/16)*Y.B n := by
  obtain ⟨C,hC,hu⟩ := Y.flat_second G
  have hδ : 0 < 4*(1/(112*C))^2 := by positivity
  filter_upwards [Y.flat_upper G hb hp hδ,
    (Y.B_grow G).eventually (eventually_ge_atTop 2)] with n hn hB
  have hm := gap_part hC (G.B_pos (Y.one n)) (Y.flat_integrable G n) (hu n).1 (hu n).2 hn
  rw [Y.flat_mean G n] at hm
  linarith only [hm,Y.short_large G n hB]

end GapRow

end

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
