/-
Le Chen. The random number of layers taken from each run: binomial with rate a for a run with
a mean of at least r, cut off at a quarter of the mean, and zero for a shorter run. The layer
cost is a sum over the runs, so its exponential factors and only a total weight and a mean per
run are needed. Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.BoxSumTarget
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace TetrominoDeposition.Mix

lemma exp_two {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1/2) : Real.exp (-(2*x)) ≤ 1-x := by
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ (Real.add_one_le_exp (2*x))
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma cut_gen (p z : ℝ) (N : ℕ) :
    ∑ k ∈ range (N+1), cutWeight p N k * z^k = (1-p+p*z)^N := by
  rw [add_comm (1-p),add_pow]
  exact sum_congr rfl fun k _ => by rw [cutWeight,mul_pow]; ring

lemma cut_mean (p z : ℝ) (N : ℕ) :
    ∑ k ∈ range (N+1), cutWeight p N k * z^k * k = N*(p*z)*(1-p+p*z)^(N-1) := by
  cases N with
  | zero => simp
  | succ N =>
    rw [sum_range_succ',← cut_gen,mul_sum,Nat.add_sub_cancel]
    simp only [Nat.cast_zero,mul_zero,add_zero]
    refine sum_congr rfl fun k _ => ?_
    have h : ((N+1:ℕ):ℝ) * (N.choose k : ℝ) = ((N+1).choose (k+1) : ℝ) * ((k+1:ℕ):ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq N k
    unfold cutWeight
    rw [show N+1-(k+1) = N-k by omega,pow_succ p,pow_succ z]
    calc _ = (((N+1).choose (k+1) : ℝ) * ((k+1:ℕ):ℝ)) * (p^k*p*(1-p)^(N-k)*(z^k*z)) := by ring
      _ = _ := by rw [← h]; ring

/-- Weights f on A with total between exp(-g) and 1, and a sum of f c of at least exp(-g) h. -/
structure Ample {β : Type*} (A : Finset β) (f c : β → ℝ) (g h : ℝ) : Prop where
  pos : ∀ x ∈ A, 0 ≤ f x
  count : ∀ x ∈ A, 0 ≤ c x
  low : Real.exp (-g) ≤ ∑ x ∈ A, f x
  up : ∑ x ∈ A, f x ≤ 1
  mean : Real.exp (-g) * h ≤ ∑ x ∈ A, f x * c x

section Ample

variable {β γ : Type*} {A : Finset β} {B : Finset γ} {f c : β → ℝ} {f' c' : γ → ℝ}
  {g g' h h' : ℝ}

lemma Ample.nonneg (hA : Ample A f c g h) : 0 ≤ ∑ x ∈ A, f x * c x :=
  sum_nonneg fun x hx => mul_nonneg (hA.pos x hx) (hA.count x hx)

lemma Ample.scale (hA : Ample A f c g h) {s t : ℝ} (hs : Real.exp (-t) ≤ s) :
    Real.exp (-(t+g)) * h ≤ s * ∑ x ∈ A, f x * c x := by
  have hs' : 0 ≤ s := (Real.exp_pos _).le.trans hs
  by_cases hh : 0 ≤ h
  · rw [neg_add,Real.exp_add,mul_assoc]
    exact mul_le_mul hs hA.mean (mul_nonneg (Real.exp_pos _).le hh) hs'
  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_le.1 hh).le).trans
      (mul_nonneg hs' hA.nonneg)

lemma Ample.prod (hA : Ample A f c g h) (hB : Ample B f' c' g' h') :
    Ample (A ×ˢ B) (fun x => f x.1 * f' x.2) (fun x => c x.1 + c' x.2) (g+g') (h+h') := by
  have e₁ : ∑ x ∈ A ×ˢ B, f x.1 * f' x.2 = (∑ x ∈ A, f x) * ∑ y ∈ B, f' y := by
    rw [sum_product,sum_mul_sum]
  have e₂ : ∑ x ∈ A ×ˢ B, f x.1 * f' x.2 * (c x.1 + c' x.2) =
      (∑ y ∈ B, f' y) * (∑ x ∈ A, f x * c x) + (∑ x ∈ A, f x) * ∑ y ∈ B, f' y * c' y := by
    rw [mul_comm (∑ y ∈ B, f' y),sum_mul_sum,sum_mul_sum,sum_product,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  refine ⟨fun x hx => ?_,fun x hx => ?_,?_,?_,?_⟩
  · exact mul_nonneg (hA.pos _ (mem_product.1 hx).1) (hB.pos _ (mem_product.1 hx).2)
  · exact add_nonneg (hA.count _ (mem_product.1 hx).1) (hB.count _ (mem_product.1 hx).2)
  · rw [e₁,neg_add,Real.exp_add]
    exact mul_le_mul hA.low hB.low (Real.exp_pos _).le (sum_nonneg hA.pos)
  · rw [e₁]
    exact (mul_le_mul hA.up hB.up (sum_nonneg hB.pos) zero_le_one).trans_eq (one_mul 1)
  · rw [e₂,mul_add]
    refine add_le_add ?_ (hB.scale hA.low)
    rw [add_comm g]
    exact hA.scale hB.low

lemma Ample.image [DecidableEq γ] (e : β → γ) (he : Function.Injective e)
    (hA : Ample A (fun x => f' (e x)) (fun x => c' (e x)) g h) : Ample (A.image e) f' c' g h := by
  have s (F : γ → ℝ) : ∑ y ∈ A.image e, F y = ∑ x ∈ A, F (e x) := sum_image he.injOn
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hy
    exact hA.pos x hx
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.1 hy
    exact hA.count x hx
  · rw [s]; exact hA.low
  · rw [s]; exact hA.up
  · rw [s]; exact hA.mean

end Ample

variable {ι : Type*} [Fintype ι] {a r : ℝ}

/-- The numbers of layers allowed for a run. -/
def layerSet (r : ℝ) (n : ι → ℕ) : Finset ℕ :=
  if r ≤ runMean n then (range (trials n + 1)).filter fun k : ℕ => (k:ℝ) ≤ runMean n/4 else {0}

lemma trials_le [Nonempty ι] (n : ι → ℕ) : (trials n : ℝ) ≤ runMean n := Nat.cast_div_le

lemma le_trials [Nonempty ι] (n : ι → ℕ) : runMean n ≤ trials n + 1 := by
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [runMean,div_le_iff₀ hc]
  have := Nat.lt_div_mul_add (a:=∑ i, n i) (Fintype.card_pos (α:=ι))
  have h : ∑ i, n i ≤ (trials n + 1) * Fintype.card ι := by
    unfold trials
    rw [add_mul,one_mul]
    exact this.le
  exact_mod_cast h

lemma layer_fit {n : ι → ℕ} {k : ℕ} (hr : 0 < r) (hn : EvenRun r n)
    (hk : k ∈ layerSet r n) : Fit n k := by
  unfold layerSet at hk
  split_ifs at hk with h
  · exact Or.inr ⟨hr.trans_le h,fun i => by linarith [(abs_le.1 (hn h i)).1],(mem_filter.1 hk).2⟩
  · exact Or.inl (mem_singleton.1 hk)

lemma cost_zero (n : ι → ℕ) : runCost n 0 = 0 := by simp [runCost]

lemma cost_nonneg (n : ι → ℕ) (k : ℕ) : 0 ≤ runCost n k := by
  unfold runCost runSpread
  positivity

lemma short_ample [Nonempty ι] (ha : 0 < a) (ha' : a ≤ 1/8) (n : ι → ℕ)
    (h : ¬ r ≤ runMean n) :
    Ample (layerSet r n) (fun k => cutWeight a (trials n) k * Real.exp (-runCost n k))
      (fun k => (k:ℝ)) (8*a*longSpread r n + 2*a*(1+r))
      (a*longLayers r n/2 - 4*a*longSpread r n) := by
  have e₁ : longSpread r n = 0 := by rw [longSpread,ite_eq_right h]
  have e₂ : longLayers r n = 0 := by rw [longLayers,ite_eq_right h]
  have e₃ : layerSet r n = {0} := by rw [layerSet,ite_eq_right h]
  have hN : (trials n : ℝ) ≤ r := (trials_le n).trans (not_le.1 h).le
  have h₁ : (0:ℝ) ≤ 1-a := by linarith
  rw [e₁,e₂,e₃]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k _
    exact mul_nonneg (cutWeight_nonneg ha.le (by linarith) _ _) (Real.exp_pos _).le
  · exact fun k _ => Nat.cast_nonneg k
  · simp only [sum_singleton,cost_zero,neg_zero,Real.exp_zero,mul_one,cutWeight,
      Nat.choose_zero_right,Nat.cast_one,pow_zero,Nat.sub_zero,one_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_two ha.le (by linarith)) (trials n))
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  · simp only [sum_singleton,cost_zero,neg_zero,Real.exp_zero,mul_one,cutWeight,
      Nat.choose_zero_right,Nat.cast_one,pow_zero,Nat.sub_zero,one_mul]
    exact pow_le_one₀ h₁ (by linarith)
  · simp

lemma long_ample [Nonempty ι] (ha : 0 < a) (ha' : a ≤ 1/8) (hr : 264 ≤ r) (n : ι → ℕ)
    (hx : a*longSpread r n ≤ 1) (h : r ≤ runMean n) :
    Ample (layerSet r n) (fun k => cutWeight a (trials n) k * Real.exp (-runCost n k))
      (fun k => (k:ℝ)) (8*a*longSpread r n + 2*a*(1+r))
      (a*longLayers r n/2 - 4*a*longSpread r n) := by
  have e₂ : longLayers r n = trials n := by rw [longLayers,ite_eq_left h]
  have e₃ : layerSet r n = (range (trials n + 1)).filter fun k : ℕ => (k:ℝ) ≤ runMean n/4 := by
    rw [layerSet,ite_eq_left h]
  have e₁ : longSpread r n = runSpread n (runMean n)/runMean n := by
    rw [longSpread,ite_eq_left h]
  have hN := trials_le n
  have hN' := le_trials n
  rw [e₂,e₃]
  set ν := runMean n
  set N := trials n
  have hν : 264 ≤ ν := hr.trans h
  have hν₀ : 0 < ν := by linarith
  let σ := runSpread n ν/ν^2
  have hσ : 0 ≤ σ := by
    unfold σ runSpread
    positivity
  have eσ : longSpread r n = σ*ν := by
    rw [e₁]
    unfold σ
    field_simp
  rw [eσ] at hx ⊢
  let y := Real.exp (-(4*σ))
  have hy : 0 < y := Real.exp_pos _
  have hy₁ : y ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hy₂ : 1-4*σ ≤ y := by linarith [Real.add_one_le_exp (-(4*σ))]
  have ey (k : ℕ) : Real.exp (-runCost n k) = y^k := by
    rw [← Real.exp_natCast_mul]
    congr 1
    unfold runCost σ
    ring
  simp only [ey]
  have hw (k : ℕ) : 0 ≤ cutWeight a N k := cutWeight_nonneg ha.le (by linarith) _ _
  set x := 8*(a*(σ*ν)) with hxd
  have hx₈ : x ≤ 8 := by linarith
  let E := Real.exp (-x)
  have hE : 0 < E := Real.exp_pos _
  let q := 1-a+a*y
  have hq₀ : 0 < q := by
    unfold q
    nlinarith
  have hq₁ : q ≤ 1 := by
    unfold q
    nlinarith
  have hq : E ≤ q^N := by
    have h₁ : Real.exp (-(2*(a*(1-y)))) ≤ q := by
      refine (exp_two (mul_nonneg ha.le (by linarith)) (by nlinarith)).trans_eq ?_
      unfold q
      ring
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h₁ N)
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h₂ : a*(1-y) ≤ a*(4*σ) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    have h₃ : (N:ℝ)*(a*(1-y)) ≤ ν*(a*(4*σ)) :=
      mul_le_mul hN h₂ (mul_nonneg ha.le (by linarith)) hν₀.le
    rw [hxd]
    linarith
  -- the part above a quarter of the mean
  let T := ∑ k ∈ (range (N+1)).filter fun k : ℕ => ¬ (k:ℝ) ≤ ν/4, cutWeight a N k * y^k * k
  have hT : T ≤ a*ν/4*E := by
    let z := Real.exp (-(Real.log 2*(ν/4)))
    have h₁ : T ≤ z*∑ k ∈ range (N+1), cutWeight a N k * 2^k * k := by
      rw [mul_sum]
      refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset (fun k : ℕ => ¬ (k:ℝ) ≤ ν/4) _) fun k _ _ => ?_)
      · have hk' := not_le.1 (mem_filter.1 hk).2
        have h₂ : 1 ≤ z*2^k := by
          have : (2:ℝ)^k = Real.exp (k*Real.log 2) := by
            rw [Real.exp_natCast_mul,Real.exp_log (by norm_num)]
          rw [this,← Real.exp_add,Real.one_le_exp_iff]
          nlinarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
        have h₃ : y^k ≤ z*2^k := (pow_le_one₀ hy.le hy₁).trans h₂
        calc _ ≤ cutWeight a N k * (z*2^k) * k := by
              gcongr
              exact hw k
          _ = _ := by ring
      · have := hw k
        positivity
    rw [cut_mean] at h₁
    have h₂ : (1-a+a*2)^(N-1) ≤ Real.exp (ν/8) := by
      calc (1-a+a*2)^(N-1) ≤ (1+a)^N := by
            rw [show 1-a+a*2 = 1+a by ring]
            exact pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
        _ ≤ Real.exp a^N := by
            gcongr
            linarith [Real.add_one_le_exp a]
        _ ≤ _ := by
            rw [← Real.exp_natCast_mul]
            refine Real.exp_le_exp.2 ?_
            nlinarith
    have h₃ : z*Real.exp (ν/8) ≤ E/8 := by
      have h₄ : z*Real.exp (ν/8) ≤ Real.exp (-8)*Real.exp (-3) := by
        rw [← Real.exp_add,← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [Real.log_two_gt_d9]
      have h₅ : Real.exp (-3) ≤ 1/8 := by
        rw [Real.exp_neg,one_div]
        refine inv_anti₀ (by norm_num) ?_
        have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 3 by norm_num)
        linarith
      have h₆ : Real.exp (-8) ≤ E := Real.exp_le_exp.2 (by linarith)
      calc _ ≤ _ := h₄
        _ ≤ E*(1/8) := mul_le_mul h₆ h₅ (Real.exp_pos _).le hE.le
        _ = _ := by ring
    have hz : 0 < z := Real.exp_pos _
    calc T ≤ z*(N*(a*2)*(1-a+a*2)^(N-1)) := h₁
      _ ≤ z*(ν*(a*2)*Real.exp (ν/8)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ h₂ (pow_nonneg (by linarith) _)
          (by positivity)) hz.le
        exact mul_le_mul_of_nonneg_right hN (by positivity)
      _ = ν*(a*2)*(z*Real.exp (ν/8)) := by ring
      _ ≤ ν*(a*2)*(E/8) := by gcongr
      _ = _ := by ring
  have split (F : ℕ → ℝ) : ∑ k ∈ (range (N+1)).filter (fun k : ℕ => (k:ℝ) ≤ ν/4), F k =
      ∑ k ∈ range (N+1), F k - ∑ k ∈ (range (N+1)).filter fun k : ℕ => ¬ (k:ℝ) ≤ ν/4, F k :=
    eq_sub_of_add_eq (sum_filter_add_sum_filter_not _ _ _)
  have hT₀ : ∑ k ∈ (range (N+1)).filter fun k : ℕ => ¬ (k:ℝ) ≤ ν/4, cutWeight a N k * y^k ≤
      a*E := by
    have h₁ : ∑ k ∈ (range (N+1)).filter fun k : ℕ => ¬ (k:ℝ) ≤ ν/4, cutWeight a N k * y^k ≤
        4/ν*T := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      have hk' := not_le.1 (mem_filter.1 hk).2
      have h₂ : 1 ≤ 4/ν*k := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hν₀]
        linarith
      have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg (hw k) (pow_nonneg hy.le k))
      linarith
    refine h₁.trans ((mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq ?_)
    field_simp
  have hg : Real.exp (-(8*a*(σ*ν) + 2*a*(1+r))) ≤ E*Real.exp (-(2*a)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [hxd]
    nlinarith
  refine ⟨fun k _ => mul_nonneg (hw k) (pow_nonneg hy.le k),fun k _ => Nat.cast_nonneg k,
    ?_,?_,?_⟩
  · refine hg.trans ?_
    rw [split,cut_gen]
    have := mul_le_mul_of_nonneg_left (exp_two ha.le (by linarith)) hE.le
    change q^N - _ ≥ _
    linarith
  · refine (sum_le_sum fun k _ => ?_).trans (cut_column ha.le (by linarith) N _)
    exact mul_le_of_le_one_right (hw k) (pow_le_one₀ hy.le hy₁)
  · have h₀ : 0 ≤ ∑ k ∈ (range (N+1)).filter (fun k : ℕ => (k:ℝ) ≤ ν/4),
        cutWeight a N k * y^k * k :=
      sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hw k) (pow_nonneg hy.le k)) k.cast_nonneg
    by_cases hh : 0 ≤ a*N/2 - 4*a*(σ*ν)
    swap
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_le.1 hh).le).trans h₀
    have h₁ : E*(a*N/2 - 4*a*(σ*ν)) ≤ ∑ k ∈ (range (N+1)).filter (fun k : ℕ => (k:ℝ) ≤ ν/4),
        cutWeight a N k * y^k * k := by
      rw [split,cut_mean]
      have h₂ : E ≤ q^(N-1) := hq.trans (pow_le_pow_of_le_one hq₀.le hq₁ (Nat.sub_le _ _))
      have h₃ : N*(a*y)*E ≤ N*(a*y)*q^(N-1) := by gcongr
      have h₄ : (N:ℝ)*a*(1-4*σ) ≤ N*a*y := by gcongr
      have h₅ : (N:ℝ)*a*σ ≤ ν*a*σ := by gcongr
      have h₆ : a*ν ≤ a*(2*N) := by
        refine mul_le_mul_of_nonneg_left ?_ ha.le
        linarith
      have h₇ : (a*N/2 - 4*a*(σ*ν) + a*ν/4)*E ≤ N*(a*y)*E := by
        refine mul_le_mul_of_nonneg_right ?_ hE.le
        linarith
      change _ ≤ N*(a*y)*q^(N-1) - T
      linarith
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hh) h₁
    exact hg.trans (mul_le_of_le_one_right hE.le (Real.exp_le_one_iff.2 (by linarith)))

lemma run_ample [Nonempty ι] (ha : 0 < a) (ha' : a ≤ 1/8) (hr : 264 ≤ r) (n : ι → ℕ)
    (hx : a*longSpread r n ≤ 1) :
    Ample (layerSet r n) (fun k => cutWeight a (trials n) k * Real.exp (-runCost n k))
      (fun k => (k:ℝ)) (8*a*longSpread r n + 2*a*(1+r))
      (a*longLayers r n/2 - 4*a*longSpread r n) := by
  by_cases h : r ≤ runMean n
  · exact long_ample ha ha' hr n hx h
  · exact short_ample ha ha' n h

/-- The choices for the later runs. -/
def layerChoices (r : ℝ) : List (ι × (ι → ℕ)) → Finset (Cuts ι)
  | [] => {[]}
  | p :: t => (layerSet r p.2 ×ˢ layerChoices r t).image fun q => (p.1,p.2,q.1) :: q.2

lemma choices_mem {t : List (ι × (ι → ℕ))} {D : Cuts ι} (h : D ∈ layerChoices r t) :
    oldRuns D = t ∧ ∀ q ∈ D, q.2.2 ∈ layerSet r q.2.1 := by
  induction t generalizing D with
  | nil =>
    rw [mem_singleton.1 h]
    simp [oldRuns]
  | cons p t ih =>
    obtain ⟨⟨k,D'⟩,hq,rfl⟩ := mem_image.1 h
    obtain ⟨h₁,h₂⟩ := mem_product.1 hq
    obtain ⟨h₃,h₄⟩ := ih h₂
    refine ⟨?_,?_⟩
    · rw [← h₃]
      rfl
    · intro q hq
      rcases List.mem_cons.1 hq with rfl|hq
      · exact h₁
      · exact h₄ q hq

lemma choices_ample [Nonempty ι] (ha : 0 < a) (ha' : a ≤ 1/8) (hr : 264 ≤ r)
    (t : List (ι × (ι → ℕ))) (hx : ∀ p ∈ t, a*longSpread r p.2 ≤ 1) :
    Ample (layerChoices r t)
      (fun D => cutsWeight a D * Real.exp (-(D.map fun p => runCost p.2.1 p.2.2).sum))
      (fun D => ((D.map fun p => p.2.2).sum : ℕ))
      ((t.map fun p => 8*a*longSpread r p.2 + 2*a*(1+r)).sum)
      ((t.map fun p => a*longLayers r p.2/2 - 4*a*longSpread r p.2).sum) := by
  induction t with
  | nil =>
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [layerChoices,cutsWeight]
  | cons p t ih =>
    have h₁ := run_ample ha ha' hr p.2 (hx p List.mem_cons_self)
    have h₂ := h₁.prod (ih fun q hq => hx q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons,List.sum_cons]
    refine Ample.image _ ?_ ?_
    · rintro ⟨k,D⟩ ⟨l,D'⟩ h
      simp only [List.cons.injEq,Prod.mk.injEq,true_and] at h
      exact Prod.ext h.1 h.2
    · convert h₂ using 2
      · simp only [cutsWeight,List.map_cons,List.prod_cons,List.sum_cons,neg_add,Real.exp_add]
        ring
      · simp only [List.map_cons,List.sum_cons]
        push_cast
        ring

end TetrominoDeposition.Mix
