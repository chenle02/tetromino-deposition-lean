/-
Le Chen. I4a, following SQ1 Q4c. Two competing starts and the price at the remote output.
Adapted for the anchor field from this project's Ages modules, BoxOrder, RecordPairEvent,
RecordExchangeScore, RecordExchangeSide, RecordExchange, WinnerTailPrice, PairPrice. Adapted
from Sh/Scales/ChoiceExchange.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.ChoiceGain
public import TetrominoDeposition.Sh.UprightScales.TiltOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Path

open Graphical Cell

universe v

namespace Diagram

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {r : ℝ}

/-- Both starts pay at most C times D in loss. At least one attains
the central maximum, including the case of a tie. -/
def StartPair (X : Diagram Ω) (c C u r D w : ℝ) (x y : ℤ) (ω : Ω) : Prop :=
  c*w ≤ (y : ℝ)-x ∧ (y : ℝ)-x ≤ C*w ∧
  (∃ q, X.HasScore 0 r u x 0 ω q ∧ X.score 0 r u 0 ω - C*D ≤ q) ∧
  (∃ q, X.HasScore 0 r u y 0 ω q ∧ X.score 0 r u 0 ω - C*D ≤ q) ∧
  (X.HasScore 0 r u x 0 ω (X.score 0 r u 0 ω) ∨
    X.HasScore 0 r u y 0 ω (X.score 0 r u 0 ω))

def pairEvent (X : Diagram Ω) (c C u r D w : ℝ) : Set Ω :=
  {ω | ∃ x y, X.StartPair c C u r D w x y ω}

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {u v l : ℝ} {i j y : ℤ}

/-- Restoring the affine term gives the physical flow up to scaling and drift. -/
lemma price_affine (hn : good (X.N ω)) (a p u : ℝ) (y : ℤ) :
    X.score a p u y ω + u * y =
      run (3/4) (X.N ω) full (X.slab a p).val.1 (fun x => u * x) (X.slab a p).val.2 y := by
  rw [score,← Sh.incoming hn,sub_add_cancel]

lemma price_order (hn : good (X.N ω)) (a p : ℝ) (huv : u ≤ v) :
    Monotone fun y : ℤ =>
      (X.score a p v y ω + v*y) - (X.score a p u y ω + u*y) := by
  simp only [price_affine hn]
  refine run_difference (3/4) full hn (X.slab a p).property ?_
  intro i j hij
  simp only [← sub_mul]
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr hij) (sub_nonneg.mpr huv)

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {u w r p q C D : ℝ} {x y i j : ℤ}

/-- After exchanging, optimization at the new endpoints can only help. -/
lemma exchange_scores (_h : LineInput.{v}) (hn : good (X.N ω)) (hxy : x < y)
    (hji : j ≤ i) (hp : X.HasScore 0 r u i x ω p) (hq : X.HasScore 0 r u j y ω q) :
    ∃ a b, X.HasScore 0 r u j x ω a ∧ X.HasScore 0 r u i y ω b ∧ p+q ≤ a+b := by
  obtain ⟨k,hk,rfl⟩ := hp
  obtain ⟨m,hm,rfl⟩ := hq
  obtain ⟨a,b,ha,hb,hab⟩ := exchange_best hn (X.slab 0 r).property hxy.le hji hk hm
  refine ⟨_,_,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,?_⟩
  linarith only [hab]

/-- When the tilted maximizer crosses the distant central winner, the
latter reaches zero with loss at most the price increment. -/
lemma exchange_price (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hc : (0 < y ∧ j ≤ i) ∨ (y < 0 ∧ i ≤ j))
    (hi : X.HasScore 0 r w i 0 ω (X.score 0 r w 0 ω))
    (hj : X.HasScore 0 r u j y ω (X.score 0 r u y ω))
    (hb : X.score 0 r w y ω - X.score 0 r u y ω + (w-u)*y -
      (X.score 0 r w 0 ω - X.score 0 r u 0 ω) ≤ C*D) :
    ∃ q, X.HasScore 0 r u j 0 ω q ∧ X.score 0 r u 0 ω - C*D ≤ q := by
  have hu := hi.tilt u
  simp only [Int.cast_zero,sub_zero] at hu
  obtain ⟨p,q,hp,hq,he⟩ : ∃ p q, X.HasScore 0 r u j 0 ω p ∧ X.HasScore 0 r u i y ω q ∧
      X.score 0 r w 0 ω + (u-w)*i + X.score 0 r u y ω ≤ p+q := by
    rcases hc with ⟨hy,hji⟩|⟨hy,hij⟩
    · exact exchange_scores h hn hy hji hu hj
    · obtain ⟨a,b,ha,hb',hle⟩ := exchange_scores h hn hy hij hj hu
      exact ⟨b,a,hb',ha,by linarith only [hle]⟩
  exact ⟨p,hp,by linarith only [he,(hq.tilt w).le_score hn hd,hb]⟩

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {u w r l L R C D : ℝ} {y Z j : ℤ}

/-- The signed distance f is measured from Z in the direction of the change
of slope. Use the tilted winner through equality, and exchange beyond it. -/
lemma exchange_candidate (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hl : 0 < l) (hL : 1 ≤ L) (hD : 0 < D) (hR : 1 ≤ R) (hC : L*R ≤ C)
    (f : ℤ → ℝ) (hf : ∀ i : ℤ, (w-u)*((i : ℝ)-Z) = L*l*f i)
    (hc : ∀ i, f j < f i → (0 < y ∧ j ≤ i) ∨ (y < 0 ∧ i ≤ j))
    (hj : X.HasScore 0 r u j y ω (X.score 0 r u y ω))
    (hs : f j ∈ Icc (D/l) (R*(D/l)))
    (hg : D/4 < X.score 0 r w 0 ω - X.score 0 r u 0 ω - (w-u)*Z)
    (hb : X.score 0 r w y ω - X.score 0 r u y ω + (w-u)*y -
      (X.score 0 r w 0 ω - X.score 0 r u 0 ω) ≤ C*D) :
    ∃ i : ℤ, 1/(4*L)*(D/l) ≤ f i ∧ f i ≤ C*(D/l) ∧
      ∃ q, X.HasScore 0 r u i 0 ω q ∧ X.score 0 r u 0 ω - C*D ≤ q := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have h₄ : 0 < 4*L := by linarith only [hL]
  have ht := mul_pos hL' hl
  have hw := div_pos hD hl
  have hRC : R ≤ C := (le_mul_of_one_le_left (zero_le_one.trans hR) hL).trans hC
  have hu := hs.2.trans (mul_le_mul_of_nonneg_right hRC hw.le)
  obtain ⟨i,hi⟩ := score_winner hn hd 0 r w 0
  rcases le_or_gt (f i) (f j) with hij|hji
  · have hi' := hi.tilt u
    simp only [Int.cast_zero,sub_zero] at hi'
    refine ⟨i,?_,hij.trans hu,_,hi',?_⟩
    · apply le_of_mul_le_mul_left _ ht
      rw [show L*l*(1/(4*L)*(D/l)) = (4*L*(1/(4*L))) * (l*(D/l))/4 by ring,
        mul_div_cancel₀ _ h₄.ne',mul_div_cancel₀ _ hl.ne',one_mul,← hf]
      linarith only [hi'.le_score hn hd,hg]
    · have hcost : L*l*f i ≤ C*D := by
        refine (mul_le_mul_of_nonneg_left (hij.trans hs.2) ht.le).trans ?_
        rw [show L*l*(R*(D/l)) = L*R*(l*(D/l)) by ring,mul_div_cancel₀ _ hl.ne']
        exact mul_le_mul_of_nonneg_right hC hD.le
      linarith only [hf i,hcost,hg,hD]
  · have hsmall : 1/(4*L) ≤ 1 :=
      (div_le_one h₄).mpr (by linarith only [hL])
    exact ⟨j,(mul_le_of_le_one_left hw.le hsmall).trans hs.1,hu,
      exchange_price h hn hd (hc i hji) hi hj hb⟩

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {u r l L R C D : ℝ} {j Z P M : ℤ}

/-- Any central winners may be used. The gain selects a side, and the
witnesses for the record event are always given in increasing order. -/
lemma record_exchange (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hl : 0 < l) (hL : 1 ≤ L) (hD : 0 < D) (hR : 1 ≤ R) (hC : L*R ≤ C) (hj : 0 < j)
    (hZ : X.HasScore 0 r u Z 0 ω (X.score 0 r u 0 ω))
    (hP : X.HasScore 0 r u P j ω (X.score 0 r u j ω))
    (hM : X.HasScore 0 r u M (-j) ω (X.score 0 r u (-j) ω))
    (hp : (P : ℝ)-Z ∈ Icc (D/l) (R*(D/l)))
    (hm : (Z : ℝ)-M ∈ Icc (D/l) (R*(D/l)))
    (hg : D/2 < X.tiltGain u r (L*l) ω)
    (bp : X.score 0 r (u+L*l) j ω - X.score 0 r u j ω + ((u+L*l)-u)*j -
      (X.score 0 r (u+L*l) 0 ω - X.score 0 r u 0 ω) ≤ C*D)
    (bm : X.score 0 r (u-L*l) (-j) ω - X.score 0 r u (-j) ω + ((u-L*l)-u)*(-j : ℤ) -
      (X.score 0 r (u-L*l) 0 ω - X.score 0 r u 0 ω) ≤ C*D) :
    ω ∈ X.pairEvent (1/(4*L)) C u r D (D/l) := by
  have hC' : 0 ≤ C :=
    (mul_nonneg (zero_le_one.trans hL) (zero_le_one.trans hR)).trans hC
  have hz : ∃ q, X.HasScore 0 r u Z 0 ω q ∧ X.score 0 r u 0 ω - C*D ≤ q :=
    ⟨_,hZ,sub_le_self _ (mul_nonneg hC' hD.le)⟩
  have hside :
      D/4 < X.score 0 r (u+L*l) 0 ω - X.score 0 r u 0 ω - ((u+L*l)-u)*Z ∨
      D/4 < X.score 0 r (u-L*l) 0 ω - X.score 0 r u 0 ω - ((u-L*l)-u)*Z := by
    unfold tiltGain at hg
    apply or_iff_not_imp_left.mpr
    intro he
    linarith only [hg,le_of_not_gt he]
  rcases hside with hg'|hg'
  · have hc (i : ℤ) (hi : (P : ℝ)-Z < (i : ℝ)-Z) :
        (0 < j ∧ P ≤ i) ∨ (j < 0 ∧ i ≤ P) :=
      .inl ⟨hj,(Int.cast_le (R := ℝ)).mp ((sub_lt_sub_iff_right _).mp hi).le⟩
    obtain ⟨i,h₁,h₂,hi⟩ := exchange_candidate (Z := Z) (u := u) (w := u+L*l)
      h hn hd hl hL hD hR hC (fun i => (i : ℝ)-Z) (by intro i; ring) hc hP hp hg' bp
    exact ⟨Z,i,h₁,h₂,hz,hi,.inl hZ⟩
  · have hc (i : ℤ) (hi : (Z : ℝ)-M < (Z : ℝ)-i) :
        (0 < -j ∧ M ≤ i) ∨ (-j < 0 ∧ i ≤ M) :=
      .inr ⟨neg_neg_of_pos hj,(Int.cast_le (R := ℝ)).mp ((sub_lt_sub_iff_left _).mp hi).le⟩
    obtain ⟨i,h₁,h₂,hi⟩ := exchange_candidate (Z := Z) (u := u) (w := u-L*l)
      h hn hd hl hL hD hR hC (fun i => (Z : ℝ)-i) (by intro i; ring) hc hM hm hg' bm
    exact ⟨i,Z,h₁,h₂,hi,hz,.inr hZ⟩

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {u r w C D δ : ℝ} {y : ℤ}

def price (X : Diagram Ω) (u r w : ℝ) (y : ℤ) (ω : Ω) : ℝ :=
  X.score 0 r w y ω - X.score 0 r u y ω + (w-u)*y -
    (X.score 0 r w 0 ω - X.score 0 r u 0 ω)

lemma price_nonneg (hk : X.KernelInput) (r : ℝ) (hy : 0 ≤ (w-u)*y) :
    ∀ᵐ ω ∂X.law, 0 ≤ X.price u r w y ω := by
  filter_upwards [hk.1] with ω hω
  unfold price
  rcases mul_nonneg_iff.mp hy with ⟨hw,hy'⟩ | ⟨hw,hy'⟩
  · have h := price_order hω.1 0 r (sub_nonneg.mp hw) (show (0:ℤ) ≤ y by exact_mod_cast hy')
    simp only [Int.cast_zero,mul_zero,add_zero] at h
    linarith only [h]
  · have h := price_order hω.1 0 r (sub_nonpos.mp hw) (show y ≤ (0:ℤ) by exact_mod_cast hy')
    simp only [Int.cast_zero,mul_zero,add_zero] at h
    linarith only [h]

lemma price_integrable (X : Diagram Ω) (h : LineInput.{v}) (u r w : ℝ) (y : ℤ) :
    Integrable (X.price u r w y) X.law :=
  (((X.score_integrable h 0 r w y).sub (X.score_integrable h 0 r u y)).add
    (integrable_const ((w-u)*y))).sub
      ((X.score_integrable h 0 r w 0).sub (X.score_integrable h 0 r u 0))

lemma price_mean (X : Diagram Ω) (h : LineInput.{v}) (u r w : ℝ) (y : ℤ) :
    (∫ ω, X.price u r w y ω ∂X.law) = (w-u)*y := by
  have hd (z : ℤ) : Integrable (fun ω => X.score 0 r w z ω - X.score 0 r u z ω) X.law :=
    (X.score_integrable h 0 r w z).sub (X.score_integrable h 0 r u z)
  have hi : Integrable
      (fun ω => X.score 0 r w y ω - X.score 0 r u y ω + (w-u)*y) X.law :=
    (hd y).add (integrable_const _)
  unfold price
  rw [integral_sub hi (hd 0),integral_add (hd y) (integrable_const _),
    integral_sub (X.score_integrable h 0 r w y) (X.score_integrable h 0 r u y),
    integral_sub (X.score_integrable h 0 r w 0) (X.score_integrable h 0 r u 0),
    integral_const,probReal_univ,one_smul,
    (X.score_law h 0 r w y).integral_eq,(X.score_law h 0 r u y).integral_eq]
  ring

lemma price_tail (h : LineInput.{v}) (hk : X.KernelInput) (r : ℝ)
    (hy : 0 ≤ (w-u)*y) (hC : 0 < C) (hD : 0 < D) (hδ : (w-u)*y ≤ (C*D)*δ) :
    X.law.real {ω | C*D < X.price u r w y ω} ≤ δ := by
  have he := mul_meas_ge_le_integral_of_nonneg
    (price_nonneg hk r hy) (X.price_integrable h u r w y) (C*D)
  rw [X.price_mean h u r w y] at he
  refine (measureReal_mono ?_).trans (le_of_mul_le_mul_left (he.trans hδ) (mul_pos hC hD))
  exact fun ω hω => (show C*D < X.price u r w y ω from hω).le

end

section

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u D l t L C δ : ℝ} {j : ℤ}

lemma price_pair (h : LineInput.{v}) (hk : X.KernelInput) (r : ℝ) (hu : 0 < l)
    (hD : 0 < D) (hL : 1 ≤ L) (ht : 1 ≤ t) (hC : 0 < C)
    (hc : L*(6*(4*t)+3) ≤ C*δ) (hw : 1 ≤ D/l) (hj : j = ⌈(4*(4*t)+2)*(D/l)⌉)
    (u : ℝ) :
    0 < j ∧ X.law.real {ω | C*D < X.price u r (u+L*l) j ω} ≤ δ ∧
      X.law.real {ω | C*D < X.price u r (u-L*l) (-j) ω} ≤ δ := by
  have h₁ : (4*(4*t)+2)*(D/l) ≤ (j:ℝ) := by rw [hj]; exact Int.le_ceil _
  have h₂ : (j:ℝ) < (4*(4*t)+2)*(D/l)+1 := by rw [hj]; exact Int.ceil_lt_add_one _
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hL' := zero_lt_one.trans_le hL
  have hj' : (0:ℝ) < j := (by positivity : 0 < (4*(4*t)+2)*(D/l)).trans_le h₁
  have h₃ : (j:ℝ) ≤ (6*(4*t)+3)*(D/l) := by
    linarith only [h₂,hw,mul_pos ht' (div_pos hD hu)]
  have h₄ := (le_div_iff₀ hu).mp (show (j:ℝ) ≤ (6*(4*t)+3)*D/l by rwa [mul_div_assoc])
  have h₅ : L*l*(j:ℝ) ≤ C*D*δ := by
    linarith only [mul_le_mul_of_nonneg_left h₄ hL'.le,mul_le_mul_of_nonneg_right hc hD.le]
  have hp : (u+L*l-u)*(j:ℝ) = L*l*(j:ℝ) := by ring
  have hm : (u-L*l-u)*((-j:ℤ):ℝ) = L*l*(j:ℝ) := by rw [Int.cast_neg]; ring
  have hpos := (mul_pos (mul_pos hL' hu) hj').le
  refine ⟨by exact_mod_cast hj',price_tail h hk r ?_ hC hD ?_,price_tail h hk r ?_ hC hD ?_⟩
  · exact hpos.trans_eq hp.symm
  · exact hp.trans_le h₅
  · exact hpos.trans_eq hm.symm
  · exact hm.trans_le h₅

end

end Diagram

end TetrominoDeposition.Sh.UprightScales.Path
