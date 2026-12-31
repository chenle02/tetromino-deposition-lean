/-
Le Chen. Proof of `UniformReturnSupply`, second part: the numbers of the
first estimate of L:mix-n-f08. The list of lower scores, each entry out and back, gives a path
that returns with the gain b l, with chance at least exp(-1.1 l I(b)). Book, Chapter 19,
"Return".
-/
module

public import TetrominoDeposition.Mix.LowerScoresTarget
public import TetrominoDeposition.Mix.ReturnChain

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Graphical (Time)
open Ages (Diagram)

/-- Convexity between b and 2b. -/
lemma rate_near {I : ℝ → ℝ} (hI : ConvexOn ℝ (Ici 0) I) {b : ℝ} (hb : 0 < b)
    (hd : I (2*b) ≤ 8 * I b) : I (1.002 * b) ≤ 1.014 * I b := by
  have h := hI.2 (show b ∈ Ici (0:ℝ) from hb.le) (show 2*b ∈ Ici (0:ℝ) from by
    change 0 ≤ 2*b; positivity) (by norm_num : (0:ℝ) ≤ 0.998) (by norm_num : (0:ℝ) ≤ 0.002)
    (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 0.998 * b + 0.002 * (2*b) = 1.002 * b by ring] at h
  linarith

/-- The factor c m^(-6) / C costs at most 0.08 a b² per unit of time once m ≥ K b^(-4). -/
lemma factor_cost {a c C K b m : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) (hb : 0 < b)
    (hm : 1 ≤ m) (hK : ((|Real.log (C/c)| + 12) / (0.08 * a))^2 ≤ K) (hKm : K ≤ b^4 * m) :
    Real.exp (-(0.08 * a * b^2 * m)) ≤ c * m^(-5:ℝ) / (C * m) := by
  have m0 : 0 < m := by linarith
  let A := |Real.log (C/c)| + 12
  have hs : √m ^ 2 = m := Real.sq_sqrt m0.le
  have s1 : 1 ≤ √m := Real.one_le_sqrt.mpr hm
  have h1 : A / (0.08 * a) ≤ b^2 * √m := by
    refine le_of_sq_le_sq ((hK.trans hKm).trans_eq ?_) (by positivity)
    rw [mul_pow, hs]; ring
  have h2 : A ≤ 0.08 * a * (b^2 * √m) := (div_le_iff₀' (by positivity)).mp h1
  have h3 : A * √m ≤ 0.08 * a * b^2 * m := by
    have := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg m)
    calc A * √m ≤ 0.08 * a * (b^2 * √m) * √m := this
      _ = 0.08 * a * b^2 * √m^2 := by ring
      _ = _ := by rw [hs]
  have h4 : Real.log m ≤ 2 * √m := by
    have := Real.log_le_rpow_div m0.le (by norm_num : (0:ℝ) < 1/2)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  have e : c * m^(-5:ℝ) / (C * m) = Real.exp (-(Real.log (C/c) + 6 * Real.log m)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), Real.exp_neg,
      mul_comm 6, Real.exp_mul, Real.exp_log m0, Real.rpow_neg m0.le,
      show (6:ℝ) = 5 + 1 by norm_num, Real.rpow_add m0, Real.rpow_one]
    field_simp
  rw [e]
  refine Real.exp_le_exp.mpr (neg_le_neg (le_trans ?_ h3))
  have h5 : |Real.log (C/c)| ≤ |Real.log (C/c)| * √m := le_mul_of_one_le_right (abs_nonneg _) s1
  have h6 : A * √m = |Real.log (C/c)| * √m + 12 * √m := by simp only [A]; ring
  linarith [le_abs_self (Real.log (C/c))]

/-- The chances of the N entries multiply to at least exp(-m N J), when the mean score is at most
g + y and the factor and the rate at y together cost at most J. -/
lemma entries_cost {N : ℕ} {m θ g y I J k C Z : ℝ} (hm : 0 < m) (hθ : 0 ≤ θ) (hk : 0 ≤ k)
    (hC : 0 < C) (z : ℕ → ℝ) (hz : ∑ i ∈ Finset.range N, z i ≤ (g + y) * (m * N))
    (one : Real.exp (m * (θ * (g + y) - I)) ≤ C * m * Z)
    (cost : Real.exp (-(m * J)) ≤ k / (C * m) * Real.exp (-(m * I))) :
    Real.exp (-(m * J)) ^ N ≤ ∏ i ∈ Finset.range N, k * Z * Real.exp (-(θ * z i)) := by
  have hZ : Real.exp (m * (θ * (g + y) - I)) / (C * m) ≤ Z :=
    (div_le_iff₀' (by positivity)).mpr one
  have step : Real.exp (-(m * J)) * Real.exp (θ * ((g + y) * m)) ≤ k * Z := by
    calc _ ≤ k / (C * m) * Real.exp (-(m * I)) * Real.exp (θ * ((g + y) * m)) :=
          mul_le_mul_of_nonneg_right cost (Real.exp_pos _).le
      _ = k * (Real.exp (m * (θ * (g + y) - I)) / (C * m)) := by
          rw [mul_assoc, ← Real.exp_add,
            show -(m * I) + θ * ((g + y) * m) = m * (θ * (g + y) - I) by ring]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ hk
  have p := pow_le_pow_left₀ (by positivity) step N
  rw [mul_pow, ← Real.exp_natCast_mul N (θ * ((g + y) * m))] at p
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  have q : Real.exp (-(θ * ((g + y) * (m * N)))) ≤
      Real.exp (-(θ * ∑ i ∈ Finset.range N, z i)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hz hθ))
  calc Real.exp (-(m * J)) ^ N
      = Real.exp (-(m * J)) ^ N * Real.exp (N * (θ * ((g + y) * m))) *
          Real.exp (-(θ * ((g + y) * (m * N)))) := by
        rw [mul_assoc, ← Real.exp_add,
          show (N:ℝ) * (θ * ((g + y) * m)) + -(θ * ((g + y) * (m * N))) = 0 by ring,
          Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul p q (Real.exp_pos _).le (le_trans (by positivity) p)

universe v

/-- **The first estimate**, from `UniformLowerScores`, which is false as it stands: Mix/ReturnEvery
has the repaired form. The width and the unit of length depend on b alone. C₀ may be increased. -/
theorem return_first (hr : UniformStickyRate.{v}) (hs : UniformLowerScores.{v}) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (b : ℝ),
      0 < b → b ≤ 1/2 → stickyRate X (2*b) ≤ 8 * stickyRate X b →
        ∃ w l₀ : ℕ, 1 ≤ w ∧ 1 ≤ l₀ ∧ (w:ℝ) ≤ C₀ * b^(-6:ℝ) ∧ (l₀:ℝ) ≤ C₀ * b^(-6:ℝ) ∧
          ∀ m : ℕ, C₀ * b^(-6:ℝ) ≤ ((m * l₀ : ℕ) : ℝ) → ∀ (s : Time) (x₀ : ℤ),
            let l : Time := ((m * l₀ : ℕ) : Time)
            let g : ℝ := X.speed 0
            ∃ F : Set (closeSites x₀ w → Time → ℕ × ℝ), MeasurableSet F ∧
              Real.exp (-(1.1 * l * stickyRate X b)) ≤
                (fieldLaw X).real {p | fieldBox x₀ w s l p ∈ F} ∧
              ∀ᵐ p ∂fieldLaw X, fieldBox x₀ w s l p ∈ F → ∃ (c : List ℤ) (q : ℝ),
                NoiseRoute X.d p.1 p.2 s true (s + l) x₀ c x₀ q ∧ g * l + b * l ≤ q := by
  obtain ⟨σ,a,C',y₀,-,-,ha,-,-,-,rate⟩ := hr
  obtain ⟨Θ,C,c,H,C₁,C₂,hΘ,hC,hc,hH,hC₁,hC₂,scores⟩ := hs
  let K : ℝ := max C₂ (((|Real.log (C/c)| + 12) / (0.08 * a))^2)
  have K2 : C₂ ≤ K := le_max_left _ _
  have K1 : 1 ≤ K := hC₂.trans K2
  refine ⟨(K+1) * (3*H + 2*C₁),by nlinarith,fun S _ X b hb hb2 hd => ?_⟩
  have hb1 : b ≤ 1 := by linarith
  obtain ⟨-,-,-,conv,bounds,-⟩ := rate S X
  obtain ⟨one,list⟩ := scores S X
  obtain ⟨low,-⟩ := bounds b hb hb1
  obtain ⟨θ,hθ,hθ',list⟩ := list b K hb hb2 K2
  set m : ℕ := ⌈K * b^(-4:ℝ)⌉₊ with hm
  -- the powers of b
  have b2 : 0 < b^(-2:ℝ) := Real.rpow_pos_of_pos hb _
  have b4 : 1 ≤ b^(-4:ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by norm_num)
  have b46 : b^(-4:ℝ) ≤ b^(-6:ℝ) := Real.rpow_le_rpow_of_exponent_ge hb hb1 (by norm_num)
  have b6 : b^(-6:ℝ) = b^(-2:ℝ) * b^(-4:ℝ) := by rw [← Real.rpow_add hb]; norm_num
  have mlow : K * b^(-4:ℝ) ≤ m := Nat.le_ceil _
  have m1 : (1:ℝ) ≤ m := le_trans (by nlinarith) mlow
  have m0 : (0:ℝ) < m := by linarith
  have mup : (m:ℝ) ≤ (K+1) * b^(-4:ℝ) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ K * b^(-4:ℝ))).le
    rw [← hm] at this
    linarith
  have mnat : 1 ≤ m := by exact_mod_cast m1
  have mup6 : (m:ℝ) ≤ (K+1) * b^(-6:ℝ) :=
    mup.trans (mul_le_mul_of_nonneg_left b46 (by linarith))
  have wlow : 2 * (H * m) ≤ (⌈2 * (H * m)⌉₊ : ℝ) := Nat.le_ceil _
  have wup : (⌈2 * (H * m)⌉₊ : ℝ) ≤ 3 * H * m := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (H * (m:ℝ)))).le
    nlinarith
  have p6 : 0 < (K+1) * b^(-6:ℝ) := by positivity
  refine ⟨⌈2 * (H * m)⌉₊,2*m,Nat.ceil_pos.mpr (by positivity),by omega,?_,?_,
    fun N hN s x₀ => ?_⟩
  · have := mul_le_mul_of_nonneg_left mup6 (by positivity : 0 ≤ 3 * H)
    nlinarith
  · push_cast
    nlinarith
  -- the number of entries
  have hN' : C₁ * b^(-2:ℝ) ≤ N := by
    have h1 : (K+1) * (2*C₁) * b^(-6:ℝ) ≤ N * (2*m) := by
      push_cast at hN
      refine le_trans ?_ hN
      nlinarith
    have h2 : (N:ℝ) * (2*m) ≤ N * (2 * ((K+1) * b^(-4:ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) N.cast_nonneg
    rw [b6] at h1
    refine le_of_mul_le_mul_right (a := 2 * ((K+1) * b^(-4:ℝ))) ?_ (by positivity)
    calc _ = (K+1) * (2*C₁) * (b^(-2:ℝ) * b^(-4:ℝ)) := by ring
      _ ≤ _ := h1.trans h2
  obtain ⟨z,x,zlow,zup,xle,tests⟩ := list N hN'
  obtain ⟨-,one⟩ := one m θ mnat hθ.le hθ'.le
  have one := one (1.002 * b) (by positivity)
  let z' : ℕ → ℤ := fun i => if h : i < N then z ⟨i,h⟩ else 0
  let x' : ℕ → ℤ := fun i => if h : i < N then x ⟨i,h⟩ else 0
  let π : ℕ → ℝ := fun i => c * (m:ℝ)^(-5:ℝ) * tiltMean X θ m * Real.exp (-(θ * z' i))
  have sumz : ∑ i ∈ Finset.range N, (z' i : ℝ) = ∑ i, (z i : ℝ) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [z']
  have Z0 : 0 ≤ tiltMean X θ m := integral_nonneg fun _ => (Real.exp_pos _).le
  have hx : ∀ i, |(x' i : ℝ)| + H * m ≤ (⌈2 * (H * m)⌉₊ : ℝ) := fun i => by
    have : |(x' i : ℝ)| ≤ H * m := by
      by_cases h : i < N
      · simp only [x', h, dite_true]; exact xle _
      · simp only [x', h, dite_false, Int.cast_zero, abs_zero]; positivity
    linarith
  have ent : ∀ i < N, Entry X (H * m) (m : Time) (π i) (z' i) (x' i) := fun i h e he s y => by
    obtain ⟨F,mF,pF,hF⟩ := tests ⟨i,h⟩ e he s y
    refine ⟨F,mF,?_,?_⟩
    · simp only [π, z', h, dite_true]; exact pF
    · filter_upwards [hF] with p k hp
      obtain ⟨l,q,r,h₁,-⟩ := k hp
      simp only [z', x', h, dite_true]
      exact ⟨l,q,r,h₁⟩
  obtain ⟨F,mF,pF,hF⟩ := out_back X x₀ (m : Time) s (fun i => by positivity) hx N ent
  have el : ((N * (2*m) : ℕ) : Time) = N * ((m:Time) + m) := by push_cast; ring
  have elr : (((N * (2*m) : ℕ) : Time) : ℝ) = 2 * (m * N) := by push_cast; ring
  rw [← el] at pF hF
  refine ⟨F,mF,le_trans ?_ pF,?_⟩
  · have hKm : K ≤ b^4 * m := by
      have h := mul_le_mul_of_nonneg_left mlow (by positivity : 0 ≤ b^4)
      have e : b^4 * b^(-4:ℝ) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hb]; norm_num
      calc K = b^4 * (K * b^(-4:ℝ)) := by rw [mul_left_comm, e, mul_one]
        _ ≤ _ := h
    have f := factor_cost (C := C) ha hc (by linarith) hb m1 (le_max_right _ _) hKm
    have near := rate_near conv hb hd
    have cost : Real.exp (-(m * (1.1 * stickyRate X b))) ≤ c * (m:ℝ)^(-5:ℝ) / (C * m) *
        Real.exp (-(m * stickyRate X (1.002 * b))) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right f (Real.exp_pos _).le)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have pos : 0 ≤ stickyRate X b := le_trans (by positivity) low
      have t : m * (0.08 * (a * b^2) + stickyRate X (1.002 * b)) ≤
          m * (1.1 * stickyRate X b) := mul_le_mul_of_nonneg_left (by linarith) m0.le
      linarith
    have all := entries_cost (N := N) m0 hθ.le (by positivity) (by linarith : 0 < C)
      (fun i => (z' i : ℝ)) (by rw [sumz]; exact zup) one cost
    rw [Finset.prod_pow]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) all 2)
    rw [elr, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  · filter_upwards [hF] with p k hp
    obtain ⟨l,q,r,hq⟩ := k hp
    refine ⟨l,q,r,le_trans ?_ hq⟩
    rw [sumz, elr]
    linarith

end TetrominoDeposition.Mix
