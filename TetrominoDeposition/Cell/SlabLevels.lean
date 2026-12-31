/-
Le Chen. The levels of one slab: the reward and the displacement of every path from one site,
tested at the multiples of ε. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerSegmentTests
public import TetrominoDeposition.Cell.PowerSegmentStraight

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Cell.Slab

open Graphical SpatialTest Competition Traced

universe v

/-- The depth of the search at the level a. -/
def levelDepth (r : ℝ) (a : ℕ) : ℕ := ⌈73 * (a * r)⌉₊

/-- The test of the level a ≥ 1 at the site i and the top time t. The bound −1
for the flat height never fails. The level 0 is no test. -/
def levelTest (t r : Time) (i : ℤ) (h v κ ε : ℝ) (A : Tag → Set Time) : ℕ → Set ClockField
  | 0 => univ
  | a+1 => straightTest t r i (levelDepth r (a+1)) h (-1) (r * (v + κ + (a+1 : ℕ) * ε)) A

variable {t r : Time} {i : ℤ} {h v κ ε : ℝ} {A : Tag → Set Time}

theorem levelTest_local (a : ℕ) : IsLocal A (levelTest t r i h v κ ε A a) := by
  cases a with
  | zero => exact ⟨univ,MeasurableSet.univ,rfl⟩
  | succ a => exact straightTest_local _ _ _ _ _ _ _ _

/-- Below the level a, every path satisfies the bound of the straight scores. -/
theorem level_bound {n : Counts} {B : Bits} (hn : good n) (hh : 0 ≤ h) {a : ℕ}
    (hA : ∀ p : Tag, p.1 ∈ Finset.Icc (i - 4*levelDepth r (a+1)) (i + 4*levelDepth r (a+1)) →
      Ioc (t-r) t ⊆ A p)
    (hx : fieldOf n B ∉ levelTest t r i h v κ ε A (a+1)) {z q : ℤ}
    (hq : passage n (marks B) (t-r) t z i = (q : WithBot ℤ)) :
    (q:ℝ) + h * |(z:ℝ) - i| ≤ r * (v + κ + (a+1) * ε) := by
  have g := mt (straight_covers hn hA) hx
  simp only [not_or, not_lt, Nat.cast_add, Nat.cast_one] at g
  obtain ⟨-,-,g₁,g₂⟩ := g
  rcases abs_cases ((z:ℝ) - i) with ⟨e,_⟩ | ⟨e,_⟩
  · have := tilted_bound hn tsub_le_self hq h
    rw [e]; linarith
  · have := tilted_bound hn tsub_le_self hq (-h)
    rw [e]; linarith

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- The probability of the level a is a power a of one number. -/
theorem level_prob (hc : MarkedClocks α P N B) (hα : 0 < (α:ℝ)) (hrt : r ≤ t)
    (hr : 1 ≤ (r:ℝ)) (hh : |h| ≤ 1/2) (hε : 0 < ε) (hε1 : ε ≤ 1) {a : ℕ}
    (hA : ∀ p : Tag, p.1 ∈ Finset.Icc (i - 4*levelDepth r a) (i + 4*levelDepth r a) →
      Ioc (t-r) t ⊆ A p)
    (m₁ : ∀ u : ℝ, |u| ≤ 1/2 →
      0 ≤ r * velocity P N (marks ∘ B) u - ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 r ω ∂P)
    (hκ : ∀ u ∈ ({h, -h} : Finset ℝ), velocity P N (marks ∘ B) u ≤ v + κ) :
    P.real {ω | fieldOf (N ω) (B ω) ∈ levelTest t r i h v κ ε A a} ≤
      (5 * Real.exp (-(ε^2 * r / (8 * (gainBound α (1/2))^2))))^a := by
  classical
  cases a with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ a =>
  have hst : t - r ≤ t := tsub_le_self
  have hd : t - (t - r) = r := tsub_tsub_cancel_of_le hrt
  let m : ℝ := (a+1 : ℕ)
  have m1 : 1 ≤ m := by simp only [m]; push_cast; linarith [(a.cast_nonneg : (0:ℝ) ≤ a)]
  let ρ := m * ε * r
  have hρ : 0 ≤ ρ := by positivity
  let k := levelDepth r (a+1)
  let D : Set Ω := {ω | chain (N ω) (t-r) k i (Ioc (t-r) t)}
  let R : ℝ → Set Ω := fun u => {ω | ρ ≤
    |lineScore (N ω) (marks (B ω)) i ⟨(t-r,t),hst⟩ .output u -
      ∫ ω, scoreFromZero N (marks ∘ B) .output u 0 r ω ∂P|}
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | fieldOf (N ω) (B ω) ∈ levelTest t r i h v κ ε A (a+1)} →
      ω ∈ D ∪ (R h ∪ R (-h)) := by
    filter_upwards [(depth_and_good hc.1).2] with ω hn hE
    have hs : ∀ u : ℝ, flow realStep (N ω) (marks (B ω)) (t-r) (initialLine u) t i - u * i =
        lineScore (N ω) (marks (B ω)) i ⟨(t-r,t),hst⟩ .output u :=
      fun u => run_score hn (marks (B ω)) hst i u
    have high : ∀ u ∈ ({h, -h} : Finset ℝ), |u| ≤ 1/2 → r * (v + κ + m * ε) <
        flow realStep (N ω) (marks (B ω)) (t-r) (initialLine u) t i - u * i → ω ∈ R u := by
      intro u hu hu' g
      rw [hs u] at g
      have b := m₁ u hu'
      have c := mul_le_mul_of_nonneg_left (hκ u hu) (zero_le_one.trans hr)
      change ρ ≤ |_ - _|
      refine le_trans ?_ (le_abs_self _)
      simp only [ρ]
      nlinarith
    rcases straight_reads hn hA hE with g | g | g | g
    · exact .inl g
    · exfalso
      obtain ⟨z₀,q₀,hq₀,-⟩ := flat_start (b := marks (B ω)) (i := i) hn hst
      have h0 := passage_stay (b := marks (B ω)) (y := i) hn hst
      obtain ⟨q,hq⟩ := WithBot.ne_bot_iff_exists.1
        (ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0) h0))
      rw [← hq] at h0
      have h0 : (0:ℤ) ≤ q := by exact_mod_cast h0
      have h1 := tilted_bound hn hst hq.symm 0
      have h0 : (0:ℝ) ≤ q := by exact_mod_cast h0
      linarith
    · exact .inr (.inl (high h (by simp) hh g))
    · exact .inr (.inr (high (-h) (by simp) (by rwa [abs_neg]) g))
  have G1 := gainBound_ge α (show (0:ℝ) ≤ 1/2 by norm_num)
  have G2 : 1 ≤ (gainBound α (1/2))^2 := one_le_pow₀ G1
  let e := Real.exp (-(m * (ε^2 * r / (8 * (gainBound α (1/2))^2))))
  have low : ε^2 * r / (8 * (gainBound α (1/2))^2) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    have : ε^2 ≤ 1 := pow_le_one₀ hε.le hε1
    have : ε^2 * r ≤ 1 * r := by gcongr
    nlinarith
  have dD : P.real D ≤ e := by
    refine (depth_tail hc hst i (T := m * r) ?_ (by positivity) (Nat.le_ceil _)).trans ?_
    · rw [← NNReal.coe_sub hst, hd]
      exact le_mul_of_one_le_left (by linarith) m1
    · refine Real.exp_le_exp.2 (neg_le_neg ?_)
      gcongr
  have dR : ∀ u : ℝ, |u| ≤ 1/2 → P.real (R u) ≤ 2 * e := by
    intro u hu
    have g := window_tail hc hα hst i hu hρ
    rw [hd] at g
    refine g.trans ?_
    have low₂ : m * ε^2 * r / 2 ≤ min (ρ^2 / (1 + (r:ℝ))) ρ := by
      refine le_min ?_ ?_
      · rw [le_div_iff₀ (by linarith)]
        have t₁ : m * ε^2 * r / 2 * (1 + r) ≤ m * ε^2 * r / 2 * (2 * r) := by
          gcongr; linarith
        have t₂ : m * (ε^2 * r^2) ≤ m * (m * (ε^2 * r^2)) := by
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) m1) (by linarith)
        simp only [ρ]; nlinarith
      · have : m * ε * r * ε ≤ m * ε * r * 1 := by gcongr
        have : 0 ≤ m * ε * r := by positivity
        simp only [ρ]; nlinarith
    gcongr
    rw [neg_div]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc m * (ε^2 * r / (8 * (gainBound α (1/2))^2))
        = m * ε^2 * r / 2 / (4 * (gainBound α (1/2))^2) := by field_simp; ring
      _ ≤ _ := by gcongr
  have e0 : 0 < e := Real.exp_pos _
  calc P.real {ω | fieldOf (N ω) (B ω) ∈ levelTest t r i h v κ ε A (a+1)}
      ≤ P.real (D ∪ (R h ∪ R (-h))) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ e + (2 * e + 2 * e) := (measureReal_union_le _ _).trans (add_le_add dD
        ((measureReal_union_le _ _).trans (add_le_add (dR h hh) (dR (-h) (by rwa [abs_neg])))))
    _ = 5 * e := by ring
    _ ≤ 5^(a+1) * e := by
        have : (5:ℝ)^1 ≤ 5^(a+1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
    _ = _ := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        simp only [e, m]; congr 2; ring

end TetrominoDeposition.Cell.Slab
