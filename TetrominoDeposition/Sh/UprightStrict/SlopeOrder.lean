/-
Le Chen. T:sh-order, I3b. Comparison of two profiles near distinct slopes on fixed
clocks. Book, Chapter 20. Adapts Sh.Strict.SlopeOrder.
-/
module

public import TetrominoDeposition.Sh.UprightStrict.Fixed
public import TetrominoDeposition.Sh.Scales.TiltOrder

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightStrict

open Graphical Cell Speed

/-- The supporting line of slope σ at b lies below g by at least η at e and at e'. -/
def Margin (g : ℝ → ℝ) (e b e' σ η : ℝ) : Prop :=
  e < b ∧ b < e' ∧ g b + σ * (e - b) + η ≤ g e ∧ g b + σ * (e' - b) + η ≤ g e'

/-- The profile p is within κ of a line of slope e on the sites at distance at most K. -/
def Near (p : Profile ℝ) (e h κ : ℝ) (K : ℕ) : Prop :=
  ∀ j : ℤ, |j| ≤ K → |p j - (e * j + h)| ≤ κ

/-- The straight score of slope u at the output i is within κ of G. -/
def Straight (n : Counts) (t : Time) (u G κ : ℝ) (i : ℤ) : Prop :=
  |flowOf n (line u) t i - u * i - G| ≤ κ

variable {n : Counts} {t : Time} {p q : Profile ℝ} {e b e' h h' κ : ℝ} {K : ℕ} {i : ℤ}

lemma start_near (hn : good n) (hd : exactDepth n) {x : ℤ} {a : ℝ}
    (hK : depth n i (initialWindow t) .output + |i| ≤ K) (h : best (3/4) n full 0 t x i = ↑a) :
    |x| ≤ K := by
  have k := (choice_bound (W := initialWindow t) (z := i) (i := x - i) (side := .output) hn hd
    reward_range (b := full) (v := a)
    (by simpa [initialWindow, EndFixed.start, EndFixed.finish] using h)).1
  have := abs_add_le (x - i) i
  rw [sub_add_cancel] at this
  linarith

/-- The winner for a profile close to a line nearly wins for the line. -/
lemma near_winner (hn : good n) (hd : exactDepth n) {G : ℝ}
    (hK : depth n i (initialWindow t) .output + |i| ≤ K) (hp : Near p e h κ K)
    (hs : Straight n t e G κ i) :
    ∃ (x : ℤ) (a : ℝ), best (3/4) n full 0 t x i = ↑a ∧ flowOf n p t i = p x + a ∧
      G - 3 * κ ≤ e * ((x:ℝ) - i) + a := by
  obtain ⟨up, x, a, ha, ea⟩ := Scales.run_best (3/4) full hn (zero_le : (0:Time) ≤ t) p i
  obtain ⟨-, z, d, hd', ed⟩ := Scales.run_best (3/4) full hn (zero_le : (0:Time) ≤ t) (line e) i
  refine ⟨x, a, ha, ea, ?_⟩
  have h1 := (abs_le.1 (hp x (start_near hn hd hK ha))).2
  have h2 := (abs_le.1 (hp z (start_near hn hd hK hd'))).1
  have h3 := (abs_le.1 hs).1
  have h4 := up z d hd'
  have e1 : flowOf n (line e) t i = e * z + d := ed
  rw [e1] at h3
  linarith

/-- One straight score bounds the reward of any path. -/
lemma straight_bound (hn : good n) {x : ℤ} {a u G : ℝ} (hs : Straight n t u G κ i)
    (ha : best (3/4) n full 0 t x i = ↑a) : u * ((x:ℝ) - i) + a ≤ G + κ := by
  have k : u * x + a ≤ flowOf n (line u) t i :=
    (Scales.run_best (3/4) full hn (zero_le : (0:Time) ≤ t) (line u) i).1 x a ha
  have := (abs_le.1 hs).2
  linarith

/-- The two runs are ordered at the tested bond on fixed clocks (E:sh-equilibrium-6). -/
theorem slope_order (hn : good n) (hd : exactDepth n) {g : ℝ → ℝ} {σ η : ℝ}
    (hg : Margin g e b e' σ η) (hκ : 4 * κ < t * η)
    (hK : ∀ i ∈ ({0, 1} : Set ℤ), depth n i (initialWindow t) .output + |i| ≤ (K:ℤ))
    (hp : Near p e h κ K) (hq : Near q e' h' κ K)
    (hs : ∀ u ∈ ({e, b, e'} : Set ℝ), ∀ i ∈ ({0, 1} : Set ℤ), Straight n t u (t * g u) κ i) :
    grad (flowOf n p t) 0 ≤ grad (flowOf n q t) 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  obtain ⟨x, a, ha, ea, la⟩ := near_winner hn hd (hK 1 (by simp)) hp (hs e (by simp) 1 (by simp))
  obtain ⟨y, d, hd', ed, ld⟩ := near_winner hn hd (hK 0 (by simp)) hq (hs e' (by simp) 0 (by simp))
  have ba := straight_bound hn (hs b (by simp) 1 (by simp)) ha
  have bd := straight_bound hn (hs b (by simp) 0 (by simp)) hd'
  push_cast at la ld ba bd
  have t0 : (0:ℝ) ≤ t := t.coe_nonneg
  have m3 := mul_le_mul_of_nonneg_left h3 t0
  have m4 := mul_le_mul_of_nonneg_left h4 t0
  have x1 : (x:ℝ) - 1 < t * σ := by
    have : (b - e) * ((x:ℝ) - 1) < (b - e) * (t * σ) := by linarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  have y1 : t * σ < y := by
    have : (e' - b) * (t * σ) < (e' - b) * (y:ℝ) := by linarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  have hxy : x ≤ y := by
    have : (x:ℝ) - 1 < y := x1.trans y1
    have : x - 1 < y := by exact_mod_cast this
    omega
  obtain ⟨c, f, hc, hf, hs'⟩ :=
    Scales.exchange_best hn (zero_le : (0:Time) ≤ t) (zero_le_one : (0:ℤ) ≤ 1) hxy hd' ha
  have k1 : p x + c ≤ flowOf n p t 0 :=
    (Scales.run_best (3/4) full hn (zero_le : (0:Time) ≤ t) p 0).1 x c hc
  have k2 : q y + f ≤ flowOf n q t 1 :=
    (Scales.run_best (3/4) full hn (zero_le : (0:Time) ≤ t) q 1).1 y f hf
  simp only [grad, zero_add]
  linarith

/-- A larger slope gives a larger bond, on the same clocks and at the same age. -/
lemma line_order (hn : good n) (t : Time) {u v : ℝ} (h : u ≤ v) (i : ℤ) :
    grad (flowOf n (line u) t) i ≤ grad (flowOf n (line v) t) i := by
  have k := Scales.run_difference (3/4) full hn (zero_le : (0:Time) ≤ t) (F := line v) (G := line u)
    (fun i j hij => by
      have : (i:ℝ) ≤ j := by exact_mod_cast hij
      simp only [line]
      nlinarith) (show i ≤ i + 1 by omega)
  simp only [grad] at k ⊢
  change flowOf n (line v) t i - flowOf n (line u) t i ≤
    flowOf n (line v) t (i+1) - flowOf n (line u) t (i+1) at k
  linarith

end TetrominoDeposition.Sh.UprightStrict
