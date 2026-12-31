/- Le Chen. B2–B4. Linear reach on every layer, Chapter 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Early.Chains

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius)

universe u

namespace Search

open Sizes

variable {g : ℝ → ℝ} {S : Scales} {C₀ c₀ R : ℝ} {d : Data} {m : Counts}

def Starts (d : Data) : Prop :=
  ∀ A ∈ ({d.A,d.right} : Set Sources), ∀ i, |(A.site i : ℝ)| ≤ d.T

/-- A real reference size and varying a require the uniform upper
endpoint of the exponent interval in the scale ratio estimate. -/
lemma starts (hs : S.Physical g) (hC : 2 ≤ C₀) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ d : Data, r ≤ d.n → d.Allowed S C₀ c₀ → Starts d := by
  let e := 2*S.b + eta S/4
  have he : 0 < 1-e := by
    unfold e
    linarith [show eta S ≤ 1-2*S.b from min_le_right _ _,hs.b_lt]
  have ht := zero_lt_one.trans_le hs.t₀_ge
  have hb : 0 ≤ 2*S.b := by linarith [hs.a_pos,hs.ab]
  have hw : 0 < S.W S.t₀ := pow_pos (hs.pos _ ht) 2
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((tendsto_rpow_atTop he).eventually_ge_atTop
    (C₀ * S.R^2 * S.W S.t₀))
  refine ⟨max S.t₀ r,hs.t₀_ge.trans (le_max_left _ _),?_⟩
  intro d hn hd
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  have hn' := ht.trans_le h₁
  have hw' : S.W d.n ≤ S.R^2 * d.n^(2*S.b) * S.W S.t₀ := by
    have hratio := (div_le_iff₀ (hs.pos _ ht)).mp (hs.ratios S.t₀ d.n le_rfl h₁).2.1
    have hpow := pow_le_pow_left₀ (hs.pos _ hn').le hratio 2
    have hp : (d.n/S.t₀)^(2*S.b) ≤ d.n^(2*S.b) :=
      Real.rpow_le_rpow (by positivity) (div_le_self hn'.le hs.t₀_ge) hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (sq_nonneg S.R)) hw.le)
    rw [show (d.n/S.t₀)^(2*S.b) = ((d.n/S.t₀)^S.b)^2 by
      rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; push_cast; ring]
    exact hpow.trans_eq (by simp only [Scales.W,Variables.width]; ring)
  have hwidth : C₀ * d.n^d.a * S.W d.n ≤ d.T := by
    have hC' : 0 ≤ C₀ := by linarith
    have hw₀ : 0 ≤ S.W d.n := sq_nonneg _
    calc C₀ * d.n^d.a * S.W d.n ≤ C₀ * d.n^(eta S/4) *
          (S.R^2 * d.n^(2*S.b) * S.W S.t₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
              hd.1 hd.2.2.2.1.2) hC') hw' hw₀ (by positivity)
         _ = (C₀ * S.R^2 * S.W S.t₀) * d.n^e := by unfold e; rw [Real.rpow_add hn']; ring
         _ ≤ d.n^(1-e) * d.n^e := mul_le_mul_of_nonneg_right (hr _ h₂) (by positivity)
         _ = d.n := by rw [← Real.rpow_add hn']; simp
         _ ≤ d.T := hd.2.1
  have hgap (i : Fin d.A.size) : (d.j : ℝ) - d.A.site i ≤ d.T :=
    (hd.2.2.2.2.2 i).2.2.trans hwidth
  have hj : (d.j : ℝ) ∈ Icc 0 (d.T : ℝ) := by
    rcases hd.2.2.2.2.1 with hj|⟨i,hi⟩
    · simp [hj]
    · have hpos : (d.A.site i : ℝ) < d.j := by exact_mod_cast (hd.2.2.2.2.2 i).1
      have hk := hgap i
      rw [hi,Int.cast_zero] at hpos hk
      exact ⟨hpos.le,by linarith⟩
  rintro A (rfl|hA) i
  · have hpos : (d.A.site i : ℝ) < d.j := by exact_mod_cast (hd.2.2.2.2.2 i).1
    rw [abs_le]
    constructor <;> linarith [hj.1,hj.2,hgap i]
  · rw [mem_singleton_iff] at hA
    subst A
    change |(d.j : ℝ)| ≤ d.T
    rw [abs_of_nonneg hj.1]; exact hj.2

def Short (d : Data) (m : Counts) (R : ℝ) : Prop :=
  ¬ Long m d.T (205*R) ⌈200*R⌉₊

lemma short_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hN : Clocks P N) (ht : 1 ≤ (d.T : ℝ)) (hR : (d.T : ℝ) ≤ R) :
    P.real {ω | ¬Short d (N ω) R} ≤ 411 * Real.exp (-R) := by
  have h1 := ht.trans hR
  have hm := Nat.le_ceil (200*R)
  have hk : 1 ≤ ⌈200*R⌉₊ := by exact_mod_cast (show (1:ℝ) ≤ ↑⌈200*R⌉₊ by linarith)
  simp only [Short,not_not]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal]
  refine (long_prob hN (by positivity) hk (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  calc (2*(205*R)+1)*Real.exp (-↑⌈200*R⌉₊) ≤ (411*Real.exp R)*Real.exp (-↑⌈200*R⌉₊) := by
          exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp R]) (by positivity)
       _ ≤ _ := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

lemma short_pay (hm : good m) (hs : Short d m R) {p : History} {a b : Layer}
    (ha : Span (pre d.T) a) (hb : Span a b) (hp : path m a b p)
    (hstart : |(p.start : ℝ)| ≤ 205*R) : pay p < 200*R := by
  have hl : p.steps.length < ⌈200*R⌉₊ := lt_of_not_ge fun h =>
    hs ⟨p.start,hstart, chain_short (segment hm ha hb hp).1 h⟩
  exact Nat.lt_ceil.mp hl

lemma short_reached (hm : good m) (hs : Short d m R) (ht : (d.T : ℝ) ≤ R)
    (hf : Starts d) {a : Layer} (ha : Span (pre d.T) a) (x : ℤ)
    (h : (Vacancy.rows m d.T d.A d.right a).A x ≠ ⊥ ∨
      (Vacancy.rows m d.T d.A d.right a).B x ≠ ⊥) : |(x : ℝ)| ≤ 201*R := by
  have bound (A : Sources) (hA : A ∈ ({d.A,d.right} : Set Sources))
      (he : arrival m A (pre d.T) a x ≠ ⊥) : |(x : ℝ)| ≤ 201*R := by
    rcases arrival_best hm A (pre d.T) a x with ⟨_,he'⟩ | ⟨_,hv,_⟩
    · exact (he he').elim
    obtain ⟨p,hp,⟨i,hi,_⟩,rfl⟩ := hv.1
    have hl : |(p.start : ℝ)| ≤ R := hi.symm ▸ (hf A hA i).trans ht
    have h₀ := span_pre (le_refl d.T)
    have hu := short_pay hm hs h₀ ha hp (by linarith [abs_nonneg (p.start : ℝ)])
    have hw := (segment hm h₀ ha hp).2
    rw [abs_le] at hw hl ⊢
    constructor <;> linarith
  exact h.elim (bound d.A (by simp)) (bound d.right (by simp))

end Search

open Search

theorem reach : Reach.{u} := by
  intro g S _ hs C₀ c₀ hC _
  obtain ⟨s,hs',hstart⟩ := starts (c₀ := c₀) hs hC
  refine ⟨201,by norm_num,?_⟩
  intro C₅ h₅ J _
  obtain ⟨t,ht⟩ := eventually_atTop.mp ((isLittleO_exp_neg_mul_rpow_atTop
    (by norm_num : (0:ℝ) < 1) (-J)).bound one_pos)
  refine ⟨411,max s t,by norm_num,hs'.trans (le_max_left _ _),?_⟩
  intro Ω _ P _ N hN d hn hd
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  let E := {ω | ¬ Short d (N ω) d.T} ∪ {ω | ¬ good (N ω)}
  have hnull : P.real {ω | ¬ good (N ω)} = 0 := by
    rw [Measure.real,ae_iff.mp (depth_and_good hN).2,ENNReal.toReal_zero]
  have he : P.real E ≤ 411 * d.n^(-J) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [hnull,add_zero]
    refine (short_prob hN (hd.1.trans hd.2.1) le_rfl).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hh := ht _ hn'
    have := hd.1
    simp only [Real.norm_eq_abs,one_mul,neg_mul,abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (show 0 ≤ d.n^(-J) by positivity)] at hh
    exact (Real.exp_le_exp.mpr (neg_le_neg hd.2.1)).trans hh
  obtain ⟨F,hF,hf,hf'⟩ := avoid he
  refine ⟨F,hF,hf,?_⟩
  intro ω hω
  have hm : good (N ω) := Classical.byContradiction fun h => hf' ω hω (.inr h)
  have hshort : Short d (N ω) d.T := Classical.byContradiction fun h => hf' ω hω (.inl h)
  exact ⟨hm,fun _ ha _ x hx => (short_reached hm hshort le_rfl (hstart d hn hd) ha x hx).trans
    (mul_le_mul_of_nonneg_right h₅ d.T.2)⟩

end TetrominoDeposition.Sh.Cuts.Parts
