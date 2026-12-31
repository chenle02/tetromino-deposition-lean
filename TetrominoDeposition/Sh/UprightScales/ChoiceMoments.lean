/-
Le Chen. I4a, following SQ1 Q4c. Large output boxes and the tilt test, Chapter 20.
Adapted for the anchor field from this project's Ages modules, WideRiseLaw, WideRiseCover,
WideRiseSites, WideRise, DeficitEstimate, AdmitMoments, AdmitGain, AdmitTail, LargeChange,
LargeGain. Adapted from Sh/Scales/ChoiceMoments.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.TestField
public import TetrominoDeposition.Ages.WideRise
public import TetrominoDeposition.Ages.ChoiceScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

open Ages.Diagram (rise_cover)

section
variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {y : ℤ} {b p : ℝ}

lemma score_le_box (X : Diagram Ω) (u r : ℝ) (hy : |(y:ℝ)| ≤ b) (ω : Ω) :
    X.score 0 r u y ω - r * X.speed u ≤ X.rise u r b ω := by
  have hf : {z : ℤ | |(z:ℝ)| ≤ b}.Finite := by
    refine (finite_Icc (-⌈b⌉) ⌈b⌉).subset ?_
    intro z hz
    have h := abs_le.mp ((show |(z:ℝ)| ≤ b from hz).trans (Int.le_ceil b))
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  exact (le_max_left _ _).trans (le_csSup (hf.image _).bddAbove ⟨y,hy,rfl⟩)

lemma score_mean_bound (h : LineInput.{v}) (hp : 0 ≤ p) (w : ℝ) :
    Integrable (X.score 0 p w 0) X.law ∧ X.mean p w ≤ p*X.speed w := by
  refine ⟨X.score_integrable h 0 p w 0,?_⟩
  obtain ⟨_,hs⟩ := speed_laws h
  obtain ⟨eq,_,hmean,_⟩ := hs Ω X.law X.N X.clocks
  have he := hmean p.toNNReal w
  rw [← eq,Real.coe_toNNReal _ hp] at he
  rw [mean,X.score_zero]
  exact he

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {b w : ℝ} {z : ℤ}

/-- The centre of a translated testing interval is itself a lattice site. -/
def riseAt (X : Diagram Ω) (u r b : ℝ) (x : ℤ) (ω : Ω) : ℝ :=
  sSup ((fun z : ℤ => max (X.score 0 r u (z+x) ω - r*X.speed u) 0) ''
    {z : ℤ | |(z:ℝ)| ≤ b})

lemma riseAt_law (X : Diagram Ω) (h : LineInput.{v}) (u r b : ℝ) (x : ℤ) :
    IdentDistrib (X.riseAt u r b x) (X.rise u r b) X.law X.law := by
  let f (z : ℤ) (S : ℝ → ℝ → ℤ → ℝ) := max (S r u z - r*X.speed u) 0
  have hm (z : ℤ) : Measurable (f z) := by
    have he : Measurable (fun S : ℝ → ℝ → ℤ → ℝ => S r u z) := measurable_id.eval.eval.eval
    exact (he.sub measurable_const).max measurable_const
  exact (X.score_field_law h 0 x).comp
    (Measurable.sSup (f := f) (Set.to_countable {z : ℤ | |(z:ℝ)| ≤ b}) (fun z _ => hm z))

private lemma rise_sites_finite (b : ℝ) : {z : ℤ | |(z:ℝ)| ≤ b}.Finite := by
  refine (finite_Icc (-⌈b⌉) ⌈b⌉).subset ?_
  intro z hz
  have h := abs_le.mp ((show |(z:ℝ)| ≤ b from hz).trans (Int.le_ceil b))
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

lemma le_riseAt (X : Diagram Ω) (u r : ℝ) (x : ℤ) (hz : |(z:ℝ)| ≤ b) (ω : Ω) :
    max (X.score 0 r u (z+x) ω - r*X.speed u) 0 ≤ X.riseAt u r b x ω :=
  le_csSup ((rise_sites_finite b).image _).bddAbove ⟨z,hz,rfl⟩

lemma rise_winner (X : Diagram Ω) (u r : ℝ) (hb : 0 ≤ b) (ω : Ω) :
    ∃ y : ℤ, |(y:ℝ)| ≤ b ∧ X.rise u r b ω = max (X.score 0 r u y ω - r*X.speed u) 0 := by
  let f (y : ℤ) := max (X.score 0 r u y ω - r*X.speed u) 0
  have hs : {y : ℤ | |(y:ℝ)| ≤ b}.Nonempty := ⟨0,by simpa using hb⟩
  obtain ⟨y,hy,he⟩ := (hs.image f).csSup_mem ((rise_sites_finite b).image f)
  exact ⟨y,hy,he.symm⟩

lemma rise_zero (X : Diagram Ω) (u r : ℝ) (ω : Ω) :
    X.rise u r 0 ω = max (X.score 0 r u 0 ω - r*X.speed u) 0 := by
  obtain ⟨y,hy,he⟩ := X.rise_winner u r le_rfl ω
  have hy' : y = 0 := by simpa using hy
  rwa [hy'] at he

lemma rise_nonneg (X : Diagram Ω) (u r : ℝ) (hb : 0 ≤ b) (ω : Ω) :
    0 ≤ X.rise u r b ω := by
  obtain ⟨_,_,he⟩ := X.rise_winner u r hb ω
  rw [he]
  exact le_max_right _ _

lemma rise_mono (X : Diagram Ω) (u r : ℝ) (hb : 0 ≤ b) (hw : b ≤ w) (ω : Ω) :
    X.rise u r b ω ≤ X.rise u r w ω := by
  obtain ⟨_,hy,he⟩ := X.rise_winner u r hb ω
  rw [he]
  exact max_le (X.score_le_box u r (hy.trans hw) ω) (X.rise_nonneg u r (hb.trans hw) ω)

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {u r w b : ℝ} {m : ℕ}

/-- No independence of the translated maxima is needed. -/
lemma rise_sq_cover (h : LineInput.{v}) (hw : 0 ≤ w) (x : ℕ → ℤ)
    (hc : ∀ y : ℤ, |(y:ℝ)| ≤ w → ∃ k ∈ Finset.range m,
      ∃ z : ℤ, |(z:ℝ)| ≤ b ∧ y = z + x k)
    (hi : Integrable (fun ω => (X.rise u r b ω)^2) X.law) :
    Integrable (fun ω => (X.rise u r w ω)^2) X.law ∧
      (∫ ω, (X.rise u r w ω)^2 ∂X.law) ≤ m * (∫ ω, (X.rise u r b ω)^2 ∂X.law) := by
  let Y (k : ℕ) (ω : Ω) := (X.riseAt u r b (x k) ω)^2
  have hl (k : ℕ) : IdentDistrib (Y k) (fun ω => (X.rise u r b ω)^2) X.law X.law :=
    (X.riseAt_law h u r b (x k)).sq
  have hy (k) (_ : k ∈ Finset.range m) : Integrable (Y k) X.law :=
    (hl k).integrable_iff.mpr hi
  have hs := integrable_finsetSum _ hy
  have he (ω : Ω) : (X.rise u r w ω)^2 ≤ ∑ k ∈ Finset.range m, Y k ω := by
    obtain ⟨y,hy',heq⟩ := X.rise_winner u r hw ω
    obtain ⟨k,hk,z,hz,rfl⟩ := hc y hy'
    rw [heq]
    refine (pow_le_pow_left₀ (le_max_right _ _) (X.le_riseAt u r (x k) hz ω) 2).trans ?_
    exact Finset.single_le_sum (f := fun k => Y k ω) (fun _ _ => sq_nonneg _) hk
  have hw' : Integrable (fun ω => (X.rise u r w ω)^2) X.law := by
    refine hs.mono' (X.riseAt_law h u r w 0).sq.aemeasurable_snd.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he ω
  refine ⟨hw',(integral_mono hw' hs he).trans_eq ?_⟩
  rw [integral_finsetSum _ hy]
  refine (Finset.sum_congr rfl fun k _ => (hl k).integral_eq).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

lemma rise_sq_mono (h : LineInput.{v}) (hb : 0 ≤ b) (hw : b ≤ w)
    (hi : Integrable (fun ω => (X.rise u r w ω)^2) X.law) :
    Integrable (fun ω => (X.rise u r b ω)^2) X.law ∧
      (∫ ω, (X.rise u r b ω)^2 ∂X.law) ≤ ∫ ω, (X.rise u r w ω)^2 ∂X.law := by
  have he (ω : Ω) : (X.rise u r b ω)^2 ≤ (X.rise u r w ω)^2 :=
    pow_le_pow_left₀ (X.rise_nonneg u r hb ω) (X.rise_mono u r hb hw ω) 2
  have hb' : Integrable (fun ω => (X.rise u r b ω)^2) X.law := by
    refine hi.mono' (X.riseAt_law h u r b 0).sq.aemeasurable_snd.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he ω
  exact ⟨hb',integral_mono hb' hi he⟩

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u r w D : ℝ}

/-- Cover by single sites. This also gives integrability when no testing
interval has yet been fixed. -/
lemma rise_sq_sites (h : LineInput.{v}) (hw : 0 ≤ w)
    (hi : Integrable (fun ω => (max (X.score 0 r u 0 ω - r*X.speed u) 0)^2) X.law) :
    Integrable (fun ω => (X.rise u r w ω)^2) X.law ∧
      (∫ ω, (X.rise u r w ω)^2 ∂X.law) ≤ (2*(⌈w⌉₊:ℝ)+1) *
        (∫ ω, (max (X.score 0 r u 0 ω - r*X.speed u) 0)^2 ∂X.law) := by
  let M := ⌈w⌉₊
  let x (k : ℕ) : ℤ := (k:ℤ) - M
  have hc (y : ℤ) (hy : |(y:ℝ)| ≤ w) :
      ∃ k ∈ Finset.range (2*M+1), ∃ z : ℤ, |(z:ℝ)| ≤ 0 ∧ y = z + x k := by
    have hM : |(y:ℝ)| ≤ (M:ℝ) := hy.trans (Nat.le_ceil w)
    have hlo : -(M:ℤ) ≤ y := by exact_mod_cast (abs_le.mp hM).1
    have hhi : y ≤ (M:ℤ) := by exact_mod_cast (abs_le.mp hM).2
    refine ⟨(y+M).toNat,Finset.mem_range.mpr ?_,0,by simp,?_⟩
    · omega
    · unfold x
      omega
  have hi' : Integrable (fun ω => (X.rise u r 0 ω)^2) X.law := by
    simpa only [rise_zero] using hi
  simpa [M,rise_zero] using rise_sq_cover h hw x hc hi'

lemma rise_sq_single (h : LineInput.{v}) (hw : 0 ≤ w)
    (hi : Integrable (fun ω => (max (X.score 0 r u 0 ω - r*X.speed u) 0)^2) X.law)
    (he : (∫ ω, (max (X.score 0 r u 0 ω - r*X.speed u) 0)^2 ∂X.law) ≤ D^2) :
    Integrable (fun ω => (X.rise u r w ω)^2) X.law ∧
      (∫ ω, (X.rise u r w ω)^2 ∂X.law) ≤ (2*(⌈w⌉₊:ℝ)+1)*D^2 := by
  obtain ⟨hi',h'⟩ := rise_sq_sites h hw hi
  exact ⟨hi',h'.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩

lemma rise_sq_integrable (h : LineInput.{v}) (hw : 0 ≤ w) {a : ℝ} {y : ℤ}
    (hi : Integrable (fun ω => (X.score a r u y ω)^2) X.law) :
    Integrable (fun ω => (X.rise u r w ω)^2) X.law := by
  have hs := X.score_law h a r u y
  have hm := (memLp_two_iff_integrable_sq hs.aemeasurable_snd.aestronglyMeasurable).mpr
    (hs.sq.integrable_snd hi)
  have hc := (hm.sub (memLp_const (r*X.speed u))).sup (memLp_const 0)
  exact (rise_sq_sites h hw (X := X) (u := u) (r := r) hc.integrable_sq).1

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u r w D : ℝ} {N : ℕ}

/-- Cover from the leftmost lattice site. The final interval includes
the right endpoint even at exact multiples of the radius. -/
lemma wide_rise_sq (h : LineInput.{v}) (hw : 0 < w) (hN : 1 ≤ N)
    (hi : Integrable (fun ω => (X.rise u r w ω)^2) X.law)
    (he : (∫ ω, (X.rise u r w ω)^2 ∂X.law) ≤ D^2) :
    Integrable (fun ω => (X.rise u r (N*w) ω)^2) X.law ∧
      (∫ ω, (X.rise u r (N*w) ω)^2 ∂X.law) ≤ (2*(N:ℝ)+1)*D^2 := by
  let j := ⌊(N:ℝ)*w⌋
  let x (k : ℕ) := -j + ⌈(k:ℝ)*w⌉
  have hl : (j:ℝ) - ((-j:ℤ):ℝ) ≤ ((2*N:ℕ):ℝ)*w := by
    have hj : (j:ℝ) ≤ N*w := Int.floor_le _
    push_cast
    linarith only [hj]
  have hc (y : ℤ) (hy : |(y:ℝ)| ≤ N*w) :
      ∃ k ∈ Finset.range (2*N+1), ∃ z : ℤ, |(z:ℝ)| ≤ w ∧ y = z + x k := by
    have h₁ : -y ≤ j := Int.le_floor.mpr (by
      rw [Int.cast_neg]
      exact (neg_le_abs _).trans hy)
    have h₂ : y ≤ j := Int.le_floor.mpr (le_trans (le_abs_self _) hy)
    exact rise_cover hw hl (show y ∈ Icc (-j) j from ⟨by omega,h₂⟩)
  have hp := mul_pos (Nat.cast_pos.mpr hN : 0 < (N:ℝ)) hw
  obtain ⟨hi',he'⟩ := rise_sq_cover h hp.le x hc hi
  refine ⟨hi',he'.trans ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_left he (by positivity)

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u p D a γ M c C : ℝ}

lemma centred_moment (hi : Integrable (X.score 0 p u 0) X.law)
    (hm : X.mean p u ≤ p*X.speed u)
    (hd : Integrable (X.shortfall u p) X.law) :
    (∫ ω, |X.score 0 p u 0 ω - p*X.speed u| ∂X.law) ≤
      2 * ∫ ω, X.shortfall u p ω ∂X.law := by
  have h' : Integrable (fun ω => X.score 0 p u 0 ω - p*X.speed u) X.law :=
    hi.sub (integrable_const _)
  have he : (∫ ω, X.score 0 p u 0 ω - p*X.speed u ∂X.law) ≤ 0 := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_nonpos.mpr hm
  have hb : (∫ ω, |X.score 0 p u 0 ω - p*X.speed u| ∂X.law) ≤
      ∫ ω, X.score 0 p u 0 ω - p*X.speed u + 2*X.shortfall u p ω ∂X.law := by
    refine integral_mono h'.abs (h'.add (hd.const_mul 2)) ?_
    intro ω
    change |X.score 0 p u 0 ω - p*X.speed u| ≤ _ + 2 * X.shortfall u p ω
    rw [abs_le]
    unfold shortfall
    constructor <;> linarith only [le_max_left (p*X.speed u - X.score 0 p u 0 ω) 0,
      le_max_right (p*X.speed u - X.score 0 p u 0 ω) 0]
  rw [integral_add h' (hd.const_mul 2),integral_const_mul] at hb
  exact hb.trans (add_le_of_nonpos_left he)

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u p r θ T K γ M cap : ℝ}

def LocalMoments (X : Diagram Ω) (M u r D w : ℝ) : Prop :=
  (∀ p ∈ Icc 0 r,
    (∫ ω, |X.score 0 p u 0 ω - p * X.speed u| ∂X.law) ≤ M*D) ∧
  Integrable (X.shortfall u r) X.law ∧
  (∫ ω, X.shortfall u r ω ∂X.law) ≤ D ∧
  Integrable (fun ω => (X.rise u r w ω)^2) X.law ∧
  (∫ ω, (X.rise u r w ω)^2 ∂X.law) ≤ D^2

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C M u r D w l η H : ℝ}

lemma admit_gain (hk : X.KernelInput) (hs : LineInput.{v})
    (hm : X.LocalMoments M u r D w) (hr : 0 ≤ r)
    (hd : r*X.curvature u l ≤ D) (hH : 0 < H) (hη : 4*D ≤ H*η) :
    X.law.real {ω | H < X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω -
      2*r*X.speed u} ≤ η := by
  obtain ⟨ip,hp'⟩ := score_mean_bound (X := X) hs hr (u+l)
  obtain ⟨im,hm'⟩ := score_mean_bound (X := X) hs hr (u-l)
  let Y := fun ω => X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω -
    2*r*X.speed u + 2*X.shortfall u r ω
  have ia : Integrable (fun ω => X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω) X.law :=
    ip.add im
  have ib : Integrable (fun ω => X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω -
      2*r*X.speed u) X.law := ia.sub (integrable_const _)
  have hi : Integrable Y X.law := ib.add (hm.2.1.const_mul 2)
  have hy : 0 ≤ᵐ[X.law] Y := by
    filter_upwards [hk.1] with ω hω
    change 0 ≤ Y ω
    unfold Y shortfall
    linarith only [score_midpoint hω.1 hω.2 0 r u l 0,
      le_max_left (r*X.speed u - X.score 0 r u 0 ω) 0]
  have hmean : (∫ ω, Y ω ∂X.law) ≤ 4*D := by
    unfold Y
    rw [integral_add ib (hm.2.1.const_mul 2),
      integral_sub ia (integrable_const _),integral_add ip im,integral_const,
      probReal_univ,one_smul,integral_const_mul]
    unfold curvature at hd
    unfold mean at hp' hm'
    linarith only [hp',hm',hd,hm.2.2.1]
  apply le_of_mul_le_mul_left _ hH
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg hy hi H).trans (hmean.trans hη))
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) hH.le
  intro ω hω
  exact le_trans (le_of_lt hω)
    (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_max_right _ _)))

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u l r D M a c C η A c' C' : ℝ} {N : ℕ}

lemma LocalMoments.test (hm : X.LocalMoments M u r D (D/l))
    (h : LineInput.{v}) (hk : X.KernelInput)
    (hr : 0 ≤ r) (hl : l ∈ Ioc 0 1) (hD : 0 < D)
    (hd : r*X.curvature u l ≤ D) (hN : 3 ≤ N)
    (hM : M ≤ N) (hη : 4 ≤ (N:ℝ)*η) :
    X.TestAt η u r l (N*D) := by
  have hn : 3 ≤ (N:ℝ) := by exact_mod_cast hN
  have hN' : 0 < (N:ℝ) := by linarith only [hn]
  have h' : 2*(N:ℝ)+1 ≤ (N:ℝ)^2 := by nlinarith only [hn]
  obtain ⟨hi,hb⟩ := wide_rise_sq (N := N) h (div_pos hD hl.1) (by omega)
    hm.2.2.2.1 hm.2.2.2.2
  refine ⟨fun p hp => (hm.1 p hp).trans (mul_le_mul_of_nonneg_right hM hD.le),
    ?_,?_,admit_gain hk h hm hr hd (mul_pos hN' hD) ?_⟩
  · rwa [mul_div_assoc]
  · rw [mul_div_assoc,mul_pow]
    exact hb.trans (mul_le_mul_of_nonneg_right h' (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right hη hD.le]

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a γ M u r D l J L A : ℝ}

def tiltGain (X : Diagram Ω) (u r l : ℝ) (ω : Ω) :=
  X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω - 2*X.score 0 r u 0 ω

lemma gain_test (X : Diagram Ω) {H η : ℝ}
    (hg : X.law.real {ω | H/2 < X.tiltGain u r l ω} ≤ η/2)
    (hc : X.law.real {ω | H/4 ≤ |X.score 0 r u 0 ω - r*X.speed u|} ≤ η/2) :
    X.law.real {ω | H < X.score 0 r (u+l) 0 ω + X.score 0 r (u-l) 0 ω -
      2*r*X.speed u} ≤ η := by
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hg hc).trans_eq (by ring)))
  intro ω hω
  simp only [mem_union,mem_ofPred_eq,tiltGain] at hω ⊢
  refine or_iff_not_imp_left.mpr fun hg' => ?_
  exact le_trans (by linarith only [hω,le_of_not_gt hg'])
    (le_abs_self (X.score 0 r u 0 ω - r*X.speed u))

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u r D l M a γ V η J L A c C : ℝ}

lemma LocalMoments.centre_tail (hm : X.LocalMoments M u r D (D/l))
    (h : LineInput.{v}) (hr : 0 ≤ r) (hD : 0 < D) (hJ : 0 < J) (he : 8*M ≤ J*η) :
    X.law.real {ω | J*D/4 ≤ |X.score 0 r u 0 ω - r*X.speed u|} ≤ η/2 := by
  have hi := ((X.score_integrable h 0 r u 0).sub (integrable_const (r*X.speed u))).abs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < J*D/4)
  refine (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    hi _).trans ((hm.1 r ⟨hr,le_rfl⟩).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right he hD.le]

end

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
