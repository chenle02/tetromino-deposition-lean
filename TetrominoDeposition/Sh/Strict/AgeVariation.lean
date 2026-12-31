/-
Le Chen. T:sh-order, Q3 (E3 of P:sh-equilibrium). The comparison of two ages on fixed recent
clocks. When the speed bends by at least m r across a cell of size r, seven straight scores
force the winners to the outputs 0 and N to start in the reverse order. Exchange gives one
start that loses little at both outputs, and the common-start variation bounds the sum of the
differences of the gradients on [0,N]. The route is that of
`Ages.CellAgesProof.tests_reversal`. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Strict.SlopeOrder

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Strict

open Graphical Cell Speed Equilibrium

variable {n : Counts} {T : Time} {b r m K κ : ℝ} {N : ℕ} {g : ℝ → ℝ}

/-- The variation on [0,N] of a run minus the run from the line, from a common start x. -/
lemma line_variation (hn : good n) (F : Profile ℝ) (b d : ℝ) (N : ℕ) (x : ℤ)
    (h₀ : ∃ p : ℝ, best 1 n full 0 T x 0 = ↑p ∧ flowOf n (line b) T 0 - (b * x + p) ≤ d)
    (hN : ∃ p : ℝ, best 1 n full 0 T x N = ↑p ∧ flowOf n (line b) T N - (b * x + p) ≤ d) :
    let U := fun i : ℕ => flowOf n F T i - flowOf n (line b) T i
    (∑ i ∈ Finset.range N, |U (i+1) - U i|) ≤ U 0 + U N - 2 * (F x - b * x) + 4 * d := by
  let Q : ℤ → ℕ → ℝ → Prop := fun x i a => ∃ p : ℝ, best 1 n full 0 T x i = ↑p ∧ a = b * x + p
  have hz : (0:Time) ≤ T := zero_le
  have hQ : Ages.OrderedKernel Q := by
    constructor
    · rintro x i a c ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      rw [WithBot.coe_inj.mp (hp.symm.trans hq)]
    · rintro x y i j a c hij hyx ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      obtain ⟨c, e, hc, he, h⟩ := (Scales.ordered_best 1 full hn hz).exchange hij hyx hp hq
      exact ⟨b*y+c, b*x+e, ⟨c, hc, rfl⟩, ⟨e, he, rfl⟩, by linarith⟩
  have out (G : Profile ℝ) : Ages.OutputOn Q (fun x => G x - b * x) (fun i => flowOf n G T i) N := by
    intro i _
    obtain ⟨up, x, a, ha, e⟩ := Scales.run_best 1 full hn hz G i
    refine ⟨?_, x, b*x+a, ⟨a, ha, rfl⟩, ?_⟩
    · rintro y p ⟨q, hq, rfl⟩
      have : G y + q ≤ flowOf n G T i := up y q hq
      linarith
    · have : flowOf n G T i = G x + a := e
      linarith
  have o0 : Ages.OutputOn Q (fun _ => 0) (fun i => flowOf n (line b) T i) N := by
    have : (fun x : ℤ => line b x - b * x) = fun _ => 0 := funext fun x => by simp [line]
    exact this ▸ out (line b)
  obtain ⟨p, hp, hp'⟩ := h₀
  obtain ⟨q, hq, hq'⟩ := hN
  simpa using Ages.common_start_variation hQ o0 (out F)
    ⟨_, ⟨p, by simpa using hp, rfl⟩, by simpa using hp'⟩ ⟨_, ⟨q, hq, rfl⟩, hq'⟩

/-- The cell of size r at b: the speed bends by at least m r and at most K m r. -/
structure Kink (g : ℝ → ℝ) (b r m K : ℝ) : Prop where
  r_pos : 0 < r
  m_pos : 0 < m
  mid : ∀ x, 2 * g x ≤ g (x+r) + g (x-r)
  low : m*r ≤ (g (b+2*r) - g (b+r)) - (g (b-r) - g (b-2*r))
  up : (g (b+3*r) - g (b+2*r)) - (g (b-2*r) - g (b-3*r)) ≤ K*m*r

/-- Seven slopes tested at the outputs 0 and N give a start that loses at most 2(2K+1) T r m at
both outputs, when scored at the slope b. -/
lemma common_start (hn : good n) (hT : 0 < T) (hN : (N:ℝ) ≤ T*m/2) (hc : Kink g b r m K)
    (ht : ∀ j ∈ Finset.Icc (-3:ℤ) 3, ∀ y ∈ ({0, (N:ℤ)} : Finset ℤ),
      Straight n T (b+j*r) (T * g (b+j*r)) (T*r*m/32) y) :
    ∃ x : ℤ, (∃ p : ℝ, best 1 n full 0 T x 0 = ↑p ∧
        flowOf n (line b) T 0 - (b * x + p) ≤ 2 * ((2*K+1)*(T*r*m))) ∧
      ∃ p : ℝ, best 1 n full 0 T x N = ↑p ∧
        flowOf n (line b) T N - (b * x + p) ≤ 2 * ((2*K+1)*(T*r*m)) := by
  obtain ⟨hr, hm, hconv, h1, h2⟩ := hc
  have hz : (0:Time) ≤ T := zero_le
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have t0 : ∀ j ∈ Finset.Icc (-3:ℤ) 3, Straight n T (b+j*r) (T * g (b+j*r)) (T*r*m/32) 0 :=
    fun j hj => ht j hj 0 (by simp)
  have tN : ∀ j ∈ Finset.Icc (-3:ℤ) 3, Straight n T (b+j*r) (T * g (b+j*r)) (T*r*m/32) N :=
    fun j hj => ht j hj N (by simp)
  have a0 := abs_le.1 (t0 0 (by decide))
  have b0 := abs_le.1 (tN 0 (by decide))
  have a2 := abs_le.1 (t0 2 (by decide))
  have b2 := abs_le.1 (tN (-2) (by decide))
  obtain ⟨-, i, p, hp, ep⟩ := Scales.run_best 1 full hn hz (line (b+(2:ℤ)*r)) 0
  obtain ⟨-, j, q, hq, eq⟩ := Scales.run_best 1 full hn hz (line (b+(-2:ℤ)*r)) N
  have i1 := straight_bound hn (t0 1 (by decide)) hp
  have i3 := straight_bound hn (t0 3 (by decide)) hp
  have j1 := straight_bound hn (tN (-1) (by decide)) hq
  have j3 := straight_bound hn (tN (-3) (by decide)) hq
  change flowOf n (line (b+(2:ℤ)*r)) T 0 = (b+(2:ℤ)*r)*i + p at ep
  change flowOf n (line (b+(-2:ℤ)*r)) T N = (b+(-2:ℤ)*r)*j + q at eq
  rw [ep] at a2
  rw [eq] at b2
  push_cast at a0 b0 a2 b2 i1 i3 j1 j3
  rw [show b+0*r = b by ring] at a0 b0
  rw [one_mul] at i1
  rw [show b + -1*r = b-r by ring] at j1
  rw [show b + -2*r = b-2*r by ring] at b2
  rw [show b + -3*r = b-3*r by ring] at j3
  have c0 := hconv b
  have c1 := hconv (b+r)
  have c2 := hconv (b+2*r)
  have d1 := hconv (b-r)
  have d2 := hconv (b-2*r)
  rw [show b+r+r = b+2*r by ring, show b+r-r = b by ring] at c1
  rw [show b+2*r+r = b+3*r by ring, show b+2*r-r = b+r by ring] at c2
  rw [show b-r+r = b by ring, show b-r-r = b-2*r by ring] at d1
  rw [show b-2*r+r = b-r by ring, show b-2*r-r = b-3*r by ring] at d2
  have D1 : T*(g (b+2*r) - g (b+r)) - 2*(T*r*m/32) ≤ r*(i:ℝ) := by linarith
  have D2 : r*(i:ℝ) ≤ T*(g (b+3*r) - g (b+2*r)) + 2*(T*r*m/32) := by linarith
  have E1 : r*((j:ℝ)-N) ≤ T*(g (b-r) - g (b-2*r)) + 2*(T*r*m/32) := by linarith
  have E2 : T*(g (b-2*r) - g (b-3*r)) - 2*(T*r*m/32) ≤ r*((j:ℝ)-N) := by linarith
  have m1 := mul_le_mul_of_nonneg_left h1 hT'.le
  have m2 := mul_le_mul_of_nonneg_left h2 hT'.le
  have hP : 0 < T*r*m := by positivity
  have hji : j ≤ i := by
    have hNr := mul_le_mul_of_nonneg_left hN hr.le
    have : 0 < r*((i:ℝ)-j) := by linarith
    have h3 := (mul_pos_iff_of_pos_left hr).1 this
    have : (j:ℝ) < i := by linarith
    exact (by exact_mod_cast this : j < i).le
  have s1 := mul_le_mul_of_nonneg_left (show 2*(g (b+3*r) - g (b+2*r)) - (g (b+2*r) - g b) ≤
    2*((g (b+3*r) - g (b+2*r)) - (g (b-2*r) - g (b-3*r))) by linarith) hT'.le
  have s2 := mul_le_mul_of_nonneg_left (show (g b - g (b-2*r)) - 2*(g (b-2*r) - g (b-3*r)) ≤
    2*((g (b+3*r) - g (b+2*r)) - (g (b-2*r) - g (b-3*r))) by linarith) hT'.le
  have L0 : flowOf n (line b) T 0 - (b*i + p) ≤ (2*K+1)*(T*r*m) := by linarith
  have LN : flowOf n (line b) T N - (b*j + q) ≤ (2*K+1)*(T*r*m) := by linarith
  obtain ⟨c, e, hc, he, hs⟩ := Scales.exchange_best hn hz (Int.natCast_nonneg N) hji hp hq
  have u0 : b*j + c ≤ flowOf n (line b) T 0 :=
    (Scales.run_best 1 full hn hz (line b) 0).1 j c hc
  have uN : b*i + e ≤ flowOf n (line b) T N :=
    (Scales.run_best 1 full hn hz (line b) N).1 i e he
  have u0' : b*i + p ≤ flowOf n (line b) T 0 :=
    (Scales.run_best 1 full hn hz (line b) 0).1 i p hp
  exact ⟨i, ⟨p, hp, by linarith⟩, e, he, by linarith⟩

lemma reach_of (hn : good n) (hd : exactDepth n) {x i : ℤ} {a : ℝ}
    (h : best 1 n full 0 T x i = ↑a) : |x - i| ≤ depth n i (initialWindow T) .output :=
  (choice_bound (W := initialWindow T) (z := i) (i := x - i) (side := .output) hn hd
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp) (b := full) (v := a)
    (by simpa [initialWindow, EndFixed.start, EndFixed.finish] using h)).1

/-- One start, chosen from the clocks alone, bounds the difference of the runs below. -/
lemma run_low (hn : good n) (hd : exactDepth n) (b : ℝ) (i : ℤ) :
    ∃ x : ℤ, |x - i| ≤ depth n i (initialWindow T) .output ∧ ∀ F : Profile ℝ,
      F x - b * x ≤ flowOf n F T i - flowOf n (line b) T i := by
  have hz : (0:Time) ≤ T := zero_le
  obtain ⟨-, x, c, hc, e⟩ := Scales.run_best 1 full hn hz (line b) i
  refine ⟨x, reach_of hn hd hc, fun F => ?_⟩
  have k1 : F x + c ≤ flowOf n F T i := (Scales.run_best 1 full hn hz F i).1 x c hc
  have k2 : flowOf n (line b) T i = b * x + c := e
  linarith

lemma run_high (hn : good n) (hd : exactDepth n) (F : Profile ℝ) (b : ℝ) (i : ℤ) :
    ∃ y : ℤ, |y - i| ≤ depth n i (initialWindow T) .output ∧
      flowOf n F T i - flowOf n (line b) T i ≤ F y - b * y := by
  have hz : (0:Time) ≤ T := zero_le
  obtain ⟨-, y, a, ha, e⟩ := Scales.run_best 1 full hn hz F i
  refine ⟨y, reach_of hn hd ha, ?_⟩
  have k1 : b * y + a ≤ flowOf n (line b) T i :=
    (Scales.run_best 1 full hn hz (line b) i).1 y a ha
  have k2 : flowOf n F T i = F y + a := e
  linarith

/-- The difference of the runs at i is close to that of the starts, by a sum on the reach. -/
lemma run_osc (hn : good n) (hd : exactDepth n) (F : Profile ℝ) (b : ℝ) (i : ℤ) :
    let D : ℤ := depth n i (initialWindow T) .output
    |flowOf n F T i - flowOf n (line b) T i - (F i - b * i)| ≤
      ∑ k ∈ Finset.Icc (i - D) (i + D), |(F k - b * k) - (F i - b * i)| := by
  intro D
  have one {x : ℤ} (hx : |x - i| ≤ D) : |(F x - b * x) - (F i - b * i)| ≤
      ∑ k ∈ Finset.Icc (i - D) (i + D), |(F k - b * k) - (F i - b * i)| := by
    refine Finset.single_le_sum (f := fun k : ℤ => |(F k - b * k) - (F i - b * i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_Icc.2 ?_)
    have := abs_le.1 hx
    omega
  obtain ⟨x, hx, k1⟩ := run_low (T := T) hn hd b i
  obtain ⟨y, hy, k2⟩ := run_high (T := T) hn hd F b i
  have a1 := (abs_le.1 (one hx)).1
  have a2 := (abs_le.1 (one hy)).2
  have := k1 F
  exact abs_le.2 ⟨by linarith, by linarith⟩

end TetrominoDeposition.Sh.Strict
