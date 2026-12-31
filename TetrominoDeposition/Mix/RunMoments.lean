/-
Le Chen. Exponential moments of the counts of one run of stays with uniform sites. A bounded
tilt costs at most the Poisson price (1+x)^N ≤ exp(N x), so no factor from the length N
appears. A sum over a grid of tilts then bounds the exponential of the spread.
-/
module

public import TetrominoDeposition.Mix.RegularTarget

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {r ν z : ℝ}

lemma tally_mean (f : Fin N → ι) : runMean (tally f) = N/Fintype.card ι := by
  unfold runMean
  rw [tally_total]

lemma tilt_sum (t : ι → ℝ) (f : Fin N → ι) : ∑ i, t i*(tally f i:ℝ) = ∑ k, t (f k) := by
  have h (i : ι) : t i*(tally f i:ℝ) = ∑ k, if f k = i then t i else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp

/-- The Poisson bound for a bounded tilt of the centred counts. -/
theorem tilt_moment [Nonempty ι] (t : ι → ℝ) (ht : ∀ i, |t i| ≤ 1) (N : ℕ) :
    ∑ f : Fin N → ι, Real.exp (∑ i, t i*((tally f i:ℝ) - N/Fintype.card ι)) ≤
      (Fintype.card ι:ℝ)^N * Real.exp (N/Fintype.card ι * ∑ i, t i^2) := by
  set c : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  have hc : 0 < c := Nat.cast_pos.2 Fintype.card_pos
  have e (f : Fin N → ι) : Real.exp (∑ i, t i*((tally f i:ℝ) - N/c)) =
      Real.exp (-(N/c*∑ i, t i)) * ∏ k, Real.exp (t (f k)) := by
    rw [← Real.exp_sum,← Real.exp_add,← tilt_sum]
    congr 1
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    ring
  simp only [e]
  rw [← mul_sum,← Fintype.sum_pow (fun i => Real.exp (t i)) N]
  have h₁ : ∑ i, Real.exp (t i) ≤ c*Real.exp ((∑ i, t i + ∑ i, t i^2)/c) := by
    have h₂ : ∑ i, Real.exp (t i) ≤ ∑ i, (1 + t i + t i^2) := sum_le_sum fun i _ => by
      linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le (ht i))).2]
    refine h₂.trans ?_
    have h₃ : ∑ i, (1 + t i + t i^2) = c*((∑ i, t i + ∑ i, t i^2)/c + 1) := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
      change c + _ + _ = _
      field_simp
      ring
    rw [h₃]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hc.le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun i _ => (Real.exp_pos _).le) h₁ N) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,← Real.exp_natCast_mul,mul_left_comm,← Real.exp_add]
  congr 2
  field_simp
  ring

/-- Words with an uneven long run are rare. -/
theorem uneven_sum [Nonempty ι] (r : ℝ) (N : ℕ) [DecidablePred (EvenRun (ι:=ι) r)] :
    ∑ f : Fin N → ι, (if EvenRun r (tally f) then (0:ℝ) else 1) ≤
      2*Fintype.card ι*Real.exp (-(r/64))*(Fintype.card ι:ℝ)^N := by
  set c : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  have hc : 0 < c := Nat.cast_pos.2 Fintype.card_pos
  by_cases hr : r ≤ N/c
  swap
  · refine (sum_eq_zero fun f _ => ?_).trans_le (by positivity)
    rw [ite_eq_left]
    intro h
    rw [tally_mean] at h
    exact absurd h hr
  let g (s : ℝ) (i : ι) (f : Fin N → ι) := Real.exp (s*((tally f i:ℝ) - N/c))
  have hg (s : ℝ) (hs : |s| = 1/8) (i : ι) :
      ∑ f : Fin N → ι, g s i f ≤ c^N*Real.exp (N/c/64) := by
    have h₁ := tilt_moment (Pi.single i s) (fun j => ?_) N
    · have e₁ (f : Fin N → ι) : ∑ j, Pi.single (M:=fun _ => ℝ) i s j*((tally f j:ℝ) - N/c) =
          s*((tally f i:ℝ) - N/c) := by
        simp [Pi.single_apply,ite_mul]
      have e₂ : ∑ j, Pi.single (M:=fun _ => ℝ) i s j^2 = 1/64 := by
        have : s^2 = 1/64 := by rw [← sq_abs,hs]; norm_num
        simp [Pi.single_apply,ite_pow,this]
      refine Eq.trans_le (sum_congr rfl fun f _ => (congrArg Real.exp (e₁ f)).symm)
        (h₁.trans_eq ?_)
      rw [e₂]
      congr 2
      ring
    · by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same,hs]
        norm_num
      · rw [Pi.single_eq_of_ne hj]
        simp
  have hp (f : Fin N → ι) : (if EvenRun r (tally f) then (0:ℝ) else 1) ≤
      Real.exp (-(N/c/32)) * ∑ i, (g (1/8) i f + g (-(1/8)) i f) := by
    split_ifs with h
    · positivity
    · unfold EvenRun at h
      rw [tally_mean] at h
      push Not at h
      obtain ⟨-,i,hi⟩ := h
      have h₁ : Real.exp (N/c/32) ≤ g (1/8) i f + g (-(1/8)) i f := by
        rcases lt_abs.1 hi with hi|hi
        · refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
          exact Real.exp_le_exp.2 (by linarith)
        · refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
          exact Real.exp_le_exp.2 (by linarith)
      have h₂ := h₁.trans (single_le_sum (f:=fun i => g (1/8) i f + g (-(1/8)) i f)
        (fun i _ => (add_pos (Real.exp_pos _) (Real.exp_pos _)).le) (mem_univ i))
      calc (1:ℝ) = Real.exp (-(N/c/32))*Real.exp (N/c/32) := by rw [← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
  refine (sum_le_sum fun f _ => hp f).trans ?_
  rw [← mul_sum,sum_comm]
  have h₁ : ∑ i : ι, ∑ f : Fin N → ι, (g (1/8) i f + g (-(1/8)) i f) ≤
      c*(2*(c^N*Real.exp (N/c/64))) := by
    refine (sum_le_sum fun i _ => ?_ : _ ≤ ∑ _i : ι, 2*(c^N*Real.exp (N/c/64))).trans_eq ?_
    · rw [sum_add_distrib]
      have a₁ := hg (1/8) (by norm_num) i
      have a₂ := hg (-(1/8)) (by norm_num) i
      linarith
    · rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans ?_
  have h₂ : Real.exp (-(N/c/32))*Real.exp (N/c/64) ≤ Real.exp (-(r/64)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc _ = 2*c*(Real.exp (-(N/c/32))*Real.exp (N/c/64))*c^N := by ring
    _ ≤ _ := by gcongr

/-- The sum of exp(-j²) over the integers. -/
def gridSum : ℝ := ∑' j : ℤ, Real.exp (-(j:ℝ)^2)

lemma grid_summable : Summable fun j : ℤ => Real.exp (-(j:ℝ)^2) := by
  have h : Summable fun n : ℕ => Real.exp (-((n:ℤ):ℝ)^2) := by
    refine Real.summable_exp_neg_nat.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    simpa using this
  refine Summable.of_nat_of_neg h ?_
  simpa using h

lemma one_le_grid : 1 ≤ gridSum := by
  have h := grid_summable.le_tsum 0 fun j _ => (Real.exp_pos _).le
  rw [Int.cast_zero,zero_pow two_ne_zero,neg_zero,Real.exp_zero] at h
  exact h

def runGrid (ν : ℝ) : Finset ℤ := Icc (-⌊√ν⌋) ⌊√ν⌋

lemma mem_grid (j : ℤ) : j ∈ runGrid ν ↔ |(j:ℝ)| ≤ √ν := by
  rw [runGrid,mem_Icc,abs_le,Int.le_floor,neg_le,Int.le_floor]
  push_cast
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- The exponential of a square is at most a sum of bounded tilts. -/
lemma square_grid (hν : 1 ≤ ν) (hz : |z| ≤ ν/4) :
    Real.exp (z^2/ν/8) ≤ Real.exp (1/2) *
      ∑ j ∈ runGrid ν, Real.exp ((j:ℝ)/√ν*z - 2*(j:ℝ)^2) := by
  have h₀ : 0 < ν := by linarith
  have hs : 0 < √ν := Real.sqrt_pos.2 h₀
  have hs' : √ν*√ν = ν := Real.mul_self_sqrt h₀.le
  have h1 : 1 ≤ √ν := Real.one_le_sqrt.2 hν
  set y := z/√ν
  have hy : |y| ≤ √ν/4 := by
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    linarith
  set j := round (y/4)
  have hj := abs_le.1 (abs_sub_round (y/4))
  have hy' := abs_le.1 hy
  have hm : j ∈ runGrid ν := by
    rw [mem_grid,abs_le]
    constructor <;> linarith [hj.1,hj.2,hy'.1,hy'.2]
  have h₁ := single_le_sum (f:=fun j : ℤ => Real.exp ((j:ℝ)/√ν*z - 2*(j:ℝ)^2))
    (fun j _ => (Real.exp_pos _).le) hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e₁ : z^2/ν = y^2 := by rw [div_pow,Real.sq_sqrt h₀.le]
  have e₂ : (j:ℝ)/√ν*z = j*y := by
    change (j:ℝ)/√ν*z = j*(z/√ν)
    ring
  rw [e₁,e₂]
  nlinarith [mul_nonneg (sub_nonneg.2 hj.2) (neg_le_iff_add_nonneg.1 hj.1)]

/-- The cost of one site in the exponential moment of the spread. -/
def siteCost : ℝ := Real.exp (1/2)*gridSum

lemma one_le_siteCost : 1 ≤ siteCost :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) one_le_grid

/-- The exponential moment of the spread on even runs, with no factor from the length. -/
theorem spread_moment [Nonempty ι] (hr : 1 ≤ r) (N : ℕ) [DecidablePred (EvenRun (ι:=ι) r)] :
    ∑ f : Fin N → ι, (if EvenRun r (tally f) then Real.exp (longSpread r (tally f)/8) else 0) ≤
      siteCost^Fintype.card ι*(Fintype.card ι:ℝ)^N := by
  have hC : 1 ≤ siteCost^Fintype.card ι := one_le_pow₀ one_le_siteCost
  by_cases h : r ≤ N/(Fintype.card ι:ℝ)
  swap
  · have h₁ : ∑ f : Fin N → ι, (if EvenRun r (tally f) then
        Real.exp (longSpread r (tally f)/8) else 0) ≤ ∑ _f : Fin N → ι, (1:ℝ) := by
      refine sum_le_sum fun f _ => ?_
      have : longSpread r (tally f) = 0 := by
        unfold longSpread
        rw [tally_mean,ite_eq_right h]
      rw [this]
      split_ifs <;> simp
    refine h₁.trans ?_
    have e : ∑ _f : Fin N → ι, (1:ℝ) = (Fintype.card ι:ℝ)^N := by simp
    rw [e]
    exact le_mul_of_one_le_left (by positivity) hC
  set c : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  set ν : ℝ := N/c
  have hν : 1 ≤ ν := hr.trans h
  have h₀ : 0 < ν := by linarith
  have hs : 0 < √ν := Real.sqrt_pos.2 h₀
  let w (f : Fin N → ι) (i : ι) (j : ℤ) := Real.exp ((j:ℝ)/√ν*((tally f i:ℝ)-ν) - 2*(j:ℝ)^2)
  have hp (f : Fin N → ι) : (if EvenRun r (tally f) then
      Real.exp (longSpread r (tally f)/8) else 0) ≤
      Real.exp (1/2)^Fintype.card ι *
        ∑ x ∈ Fintype.piFinset fun _ : ι => runGrid ν, ∏ i, w f i (x i) := by
    have hw : 0 ≤ ∑ x ∈ Fintype.piFinset fun _ : ι => runGrid ν, ∏ i, w f i (x i) :=
      sum_nonneg fun x _ => prod_nonneg fun i _ => (Real.exp_pos _).le
    split_ifs with hf
    swap
    · positivity
    have hf' := hf (by rw [tally_mean]; exact h)
    rw [tally_mean] at hf'
    have e : longSpread r (tally f)/8 = ∑ i, ((tally f i:ℝ)-ν)^2/ν/8 := by
      unfold longSpread runSpread
      rw [tally_mean,ite_eq_left h,sum_div,sum_div]
    rw [e,Real.exp_sum,← prod_univ_sum,← card_univ,← prod_const,← prod_mul_distrib]
    gcongr with i _
    exact square_grid hν (hf' i)
  refine (sum_le_sum fun f _ => hp f).trans ?_
  rw [← mul_sum,sum_comm]
  have hx : ∀ x ∈ Fintype.piFinset fun _ : ι => runGrid ν,
      ∑ f : Fin N → ι, ∏ i, w f i (x i) ≤ c^N*∏ i, Real.exp (-(x i:ℝ)^2) := by
    intro x hx
    have ht (i : ι) : |(x i:ℝ)/√ν| ≤ 1 := by
      rw [abs_div,abs_of_pos hs,div_le_one hs]
      exact (mem_grid _).1 (Fintype.mem_piFinset.1 hx i)
    have h₁ := mul_le_mul_of_nonneg_right (tilt_moment (fun i => (x i:ℝ)/√ν) ht N)
      (Real.exp_pos (-(2*∑ i, (x i:ℝ)^2))).le
    rw [sum_mul] at h₁
    refine (Eq.trans_le (sum_congr rfl fun f _ => ?_) h₁).trans_eq ?_
    · rw [← Real.exp_sum,← Real.exp_add,sum_sub_distrib,mul_sum]
      rfl
    · rw [mul_assoc,← Real.exp_add,← Real.exp_sum]
      congr 2
      have e₁ : ∑ i, ((x i:ℝ)/√ν)^2 = (∑ i, (x i:ℝ)^2)/ν := by
        rw [sum_div]
        exact sum_congr rfl fun i _ => by rw [div_pow,Real.sq_sqrt h₀.le]
      rw [e₁,sum_neg_distrib]
      change ν*((∑ i, (x i:ℝ)^2)/ν) + _ = _
      field_simp
      ring
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hx) (by positivity)).trans ?_
  rw [← mul_sum,← prod_univ_sum (t:=fun _ : ι => runGrid ν)
    (f:=fun _ j => Real.exp (-(j:ℝ)^2)),prod_const,card_univ]
  have hB : ∑ j ∈ runGrid ν, Real.exp (-(j:ℝ)^2) ≤ gridSum :=
    grid_summable.sum_le_tsum _ fun j _ => (Real.exp_pos _).le
  have hB' := pow_le_pow_left₀ (sum_nonneg fun j _ => (Real.exp_pos _).le) hB (Fintype.card ι)
  calc _ ≤ Real.exp (1/2)^Fintype.card ι*(c^N*gridSum^Fintype.card ι) := by gcongr
    _ = _ := by unfold siteCost; rw [mul_pow]; ring

end TetrominoDeposition.Mix
