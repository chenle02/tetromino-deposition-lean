/-
Le Chen. E:tt-count-tails. Tails of the reachable sites and of the number of decisions.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.PriceSampleDefs
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Exchange.Sizes

open Graphical Cell PriceSample

variable {n : Counts} {b : Marks} {s s' : Time} {x y z : ℤ} {w : Set Time} {k m : ℕ}

lemma chain_early (h : chain n s k x w) (hs : s' ≤ s) : chain n s' k x w := by
  induction k generalizing x w with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,j,hj,hr,c,hc,ht⟩ := h
    exact ⟨u,hu,j,hj,hr,c,hc,chain_mono (ih ht) (Ioo_subset_Ioo_left hs)⟩

lemma chain_drop (h : chain n s (k+1) x w) : chain n s k x w := by
  induction k generalizing x w with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u,hu,j,hj,hr,c,hc,ht⟩ := h
    exact ⟨u,hu,j,hj,hr,c,hc,ih ht⟩

lemma chain_short (h : chain n s k x w) (hm : m ≤ k) : chain n s m x w := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih (chain_drop h)

/-- A path is a chain with one step for each decision, and a step moves by at most four. -/
lemma route_chain {cs : List ℤ} (h : Route n b s x w cs y z) :
    chain n s cs.length x w ∧ |y-x| ≤ 4*cs.length := by
  induction h with
  | stop _ => exact ⟨trivial,by simp⟩
  | @step x w u a g c rest y z hu hf hit _ hr _ ih =>
    refine ⟨⟨u,hu,x-a,footprint_range _ _ hit,by simpa using hf.1,c,readers_range hr,?_⟩,?_⟩
    · simpa using ih.1
    · have h1 := child_distance hit hr
      have h2 := ih.2
      rw [abs_le] at *
      push_cast [List.length_cons]
      omega

/-- The event whose probability is estimated: a long chain from a site near the origin. -/
def Long (n : Counts) (T : Time) (R : ℝ) (m : ℕ) : Prop :=
  ∃ x : ℤ, |(x:ℝ)| ≤ R ∧ chain n 0 m x (Ioc 0 T)

lemma reach_long {bits : Bits} {T : Time} {l : Ordered.Offers} {S R : ℝ} (hR : 0 ≤ R)
    (hj : |(l.j:ℝ)| ≤ S) (hs : ∀ i, |(l.site i:ℝ)| ≤ S) (hm : 4*(m:ℝ) ≤ R-S)
    (h : R < reachVal n bits T T l) : Long n T S m := by
  unfold reachVal at h
  have hne : {r : ℝ | ∃ (q : ℚ) (x st : ℤ), 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ T ∧
      (st = l.j ∨ ∃ k : Fin l.size, l.site k = st) ∧
      passage n (marks bits) (Real.toNNReal (T - (q : ℝ))) T x st ≠ ⊥ ∧
        r = |(x : ℝ)|}.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    rw [hn,Real.sSup_empty] at h
    exact absurd h (not_lt.mpr hR)
  obtain ⟨_,⟨q,x,st,_,_,hst,hp,rfl⟩,hx⟩ := exists_lt_of_lt_csSup hne h
  have hS : |(st:ℝ)| ≤ S := by
    rcases hst with rfl | ⟨i,rfl⟩
    exacts [hj,hs i]
  have hw : (weightsAt n (marks bits) (Real.toNNReal (T - (q : ℝ))) T x st).Nonempty := by
    by_contra hn
    exact hp (by simp [passage,hn])
  obtain ⟨v,cs,hr⟩ := hw
  obtain ⟨hc,hd⟩ := route_chain hr
  refine ⟨st,hS,chain_mono (chain_early (chain_short hc ?_) (zero_le))
    (Ioc_subset_Ioc_left (zero_le))⟩
  have hd' : |(x:ℝ)-st| ≤ 4*(cs.length:ℝ) := by exact_mod_cast hd
  have ht : |(x:ℝ)| ≤ |(x:ℝ)-st| + |(st:ℝ)| := by simpa using abs_add_le ((x:ℝ)-st) st
  have : (m:ℝ) ≤ cs.length := by linarith
  exact_mod_cast this

lemma steps_long {bits : Bits} {T : Time} {l : Ordered.Offers} {R K : ℝ} (hK : 0 ≤ K)
    (hr : reachVal n bits T T l ≤ R) (hm : (m:ℝ) ≤ K)
    (h : K < stepsVal n bits T T l) : Long n T (R+5) m := by
  unfold stepsVal at h
  dsimp only at h
  obtain ⟨_,⟨sR,tR,x,k,h0,_,h2,hx,hc,rfl⟩,hk⟩ := exists_lt_of_lt_csSup (by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    rw [hn,Real.sSup_empty] at h
    exact absurd h (not_lt.mpr hK)) h
  refine ⟨x,hx.trans (by linarith),chain_mono (chain_early (chain_short hc ?_) (zero_le))
    (Ioc_subset_Ioc (zero_le) ?_)⟩
  · have : (m:ℝ) ≤ ((k+1:ℕ):ℝ) := hm.trans hk.le
    exact_mod_cast this
  · exact Real.toNNReal_le_iff_le_coe.mpr h2

lemma factor_small {T : ℝ} (hT : 0 ≤ T) (hm : 200*T ≤ m) :
    (24*T)^m / m.factorial ≤ Real.exp (-m) := by
  have he : Real.exp 2 ≤ 200/24 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hy : Real.exp 2 * (24*T) ≤ m := by nlinarith
  have h1 : (Real.exp 2 * (24*T))^m / m.factorial ≤ Real.exp m :=
    (Real.pow_div_factorial_le_exp _ (by positivity) m).trans (Real.exp_le_exp.mpr hy)
  rw [mul_pow,← Real.exp_natCast_mul,mul_div_assoc] at h1
  have h2 : (24*T)^m / m.factorial = Real.exp (-(m*2)) *
      (Real.exp (m*2) * ((24*T)^m / m.factorial)) := by
    rw [← mul_assoc,← Real.exp_add]; simp
  rw [h2]
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma long_prob (h : Clocks P N) {T : Time} {R : ℝ} (hR : 0 ≤ R) (h1 : 1 ≤ m)
    (hm : 200*(T:ℝ) ≤ m) :
    P {ω | Long (N ω) T R m} ≤ ENNReal.ofReal ((2*R+1) * Real.exp (-m)) := by
  let I := Finset.Icc (-⌊R⌋) ⌊R⌋
  have hsub : {ω | Long (N ω) T R m} ⊆
      ⋃ x ∈ I, {ω | chain (N ω) 0 m x (Ioc 0 T)} := by
    rintro ω ⟨x,hx,hc⟩
    simp only [mem_iUnion]
    refine ⟨x,Finset.mem_Icc.mpr ?_,hc⟩
    obtain ⟨ha,hb⟩ := abs_le.mp hx
    refine ⟨?_,Int.le_floor.mpr hb⟩
    have : -x ≤ ⌊R⌋ := Int.le_floor.mpr (by push_cast; linarith)
    omega
  have hp : ∀ x, P {ω | chain (N ω) 0 m x (Ioc 0 T)} ≤ ENNReal.ofReal (Real.exp (-m)) := by
    intro x
    have hd := ((depth_and_good h).1 0 T (zero_le) x m h1).2
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (hd.trans ?_)
    simpa using factor_small T.2 hm
  have hc : (I.card : ℝ) ≤ 2*R+1 := by
    have h0 : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
    have hf := Int.floor_le R
    have : ((I.card : ℤ) : ℝ) = 2*(⌊R⌋:ℝ)+1 := by
      rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [Int.cast_natCast] at this
    linarith
  calc P {ω | Long (N ω) T R m} ≤ ∑ x ∈ I, P {ω | chain (N ω) 0 m x (Ioc 0 T)} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _x ∈ I, ENNReal.ofReal (Real.exp (-m)) := Finset.sum_le_sum fun x _ => hp x
    _ = ENNReal.ofReal (I.card * Real.exp (-m)) := by
        rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _))

/-- The tail at one horizon, for every list with sites in [-T,T]. -/
theorem size_tail (h : Clocks P N) (B : Ω → Bits) {T : Time} (hT : 1 ≤ (T:ℝ))
    {l : Ordered.Offers} (hj : |(l.j:ℝ)| ≤ T) (hs : ∀ i, |(l.site i:ℝ)| ≤ T)
    {y : ℝ} (hy : 0 ≤ y) :
    P {ω | 2000*(T:ℝ)+y < reachVal (N ω) (B ω) T T l + stepsVal (N ω) (B ω) T T l} ≤
      ENNReal.ofReal (2000 * Real.exp (-(1/32)*y)) := by
  let M := 2000*(T:ℝ)+y
  let m := ⌊(M/2-T)/4⌋₊
  have hM : 2000 ≤ M := by dsimp [M]; linarith
  have hMT : 2000*(T:ℝ) ≤ M := by dsimp [M]; linarith
  have h0 : 0 ≤ (M/2-T)/4 := by linarith
  have hm1 : (m:ℝ) ≤ (M/2-T)/4 := Nat.floor_le h0
  have hm2 : (M/2-T)/4 < m+1 := Nat.lt_floor_add_one _
  have hm3 : M/16 ≤ m := by linarith
  have hm4 : 200*(T:ℝ) ≤ m := by linarith
  have hm5 : 1 ≤ m := by
    have : (1:ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hsub : {ω | M < reachVal (N ω) (B ω) T T l + stepsVal (N ω) (B ω) T T l} ⊆
      {ω | Long (N ω) T (M/2+5) m} := by
    intro ω hω
    change M < _ at hω
    by_cases hr : reachVal (N ω) (B ω) T T l ≤ M/2
    · exact steps_long (by linarith) hr (by linarith) (by linarith : M/2 < _)
    · obtain ⟨x,hx,hc⟩ := reach_long (m := m) (by linarith : 0 ≤ M/2) hj hs (by linarith)
        (not_le.mp hr)
      exact ⟨x,hx.trans (by linarith),hc⟩
  refine (measure_mono hsub).trans ((long_prob h (by linarith) hm5 hm4).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have e1 : M/32 ≤ Real.exp (M/32) := (by linarith [Real.add_one_le_exp (M/32)])
  have e2 : Real.exp (-m) ≤ Real.exp (-(M/32)) * Real.exp (-(M/32)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have e3 : Real.exp (-(M/32)) ≤ Real.exp (-(1/32)*y) := Real.exp_le_exp.mpr (by linarith)
  have e4 : M/32 * Real.exp (-(M/32)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).mpr e1
  calc (2*(M/2+5)+1) * Real.exp (-m) ≤ (64*(M/32)) *
        (Real.exp (-(M/32)) * Real.exp (-(M/32))) :=
        mul_le_mul (by linarith) e2 (Real.exp_nonneg _) (by linarith)
    _ = 64*(M/32*Real.exp (-(M/32))) * Real.exp (-(M/32)) := by ring
    _ ≤ 64*1 * Real.exp (-(1/32)*y) := mul_le_mul (by linarith) e3 (Real.exp_nonneg _) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)

end TetrominoDeposition.Exchange.Sizes

namespace TetrominoDeposition.Exchange

open Graphical Cell

/-- The width of an allowed list is below n, for large n. -/
lemma list_width {S : Shells.Variables.Scales} {v : ℝ → ℝ} (h : S.Physical v) {g η : ℝ}
    (hη : 0 < η) (hb : η ≤ 1-2*S.b) (hg : g ≤ η/4) :
    ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^g*S.W n ≤ n := by
  have ht : 0 < S.t₀ := one_pos.trans_le h.t₀_ge
  have hd : 0 < 1-(2*S.b+g) := by linarith
  have hW : 0 < S.W S.t₀ := pow_pos (h.pos _ ht) 2
  filter_upwards [((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (4*(S.R^2*S.W S.t₀)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop S.t₀] with n hn hnt
  have hn0 : (0:ℝ) < n := ht.trans_le hnt
  have hm : 1 ≤ (n:ℝ)/S.t₀ := (one_le_div ht).mpr hnt
  have hw : S.W n ≤ S.R^2*((n:ℝ)/S.t₀)^(2*S.b)*S.W S.t₀ := by
    have hs := (div_le_iff₀ (h.pos _ ht)).mp (h.ratios S.t₀ n le_rfl hnt).2.1
    have hq := pow_le_pow_left₀ (h.pos _ hn0).le hs 2
    have he : ((n:ℝ)/S.t₀)^(2*S.b) = (((n:ℝ)/S.t₀)^S.b)^2 := by
      rw [← Real.rpow_mul_natCast (by positivity)]; congr 1; push_cast; ring
    rw [he]
    exact hq.trans_eq (by simp only [Shells.Variables.Scales.W,Shells.Variables.width]; ring)
  have hb0 : 0 ≤ 2*S.b := by linarith [h.a_pos,h.ab]
  have hp : ((n:ℝ)/S.t₀)^(2*S.b) ≤ (n:ℝ)^(2*S.b) :=
    Real.rpow_le_rpow (by positivity) (div_le_self hn0.le h.t₀_ge) hb0
  have hw' : S.W n ≤ S.R^2*(n:ℝ)^(2*S.b)*S.W S.t₀ := hw.trans (by gcongr)
  have hn' : 4*(S.R^2*S.W S.t₀) ≤ (n:ℝ)^(1-(2*S.b+g)) := hn
  calc 4*(n:ℝ)^g*S.W n ≤ 4*(n:ℝ)^g*(S.R^2*(n:ℝ)^(2*S.b)*S.W S.t₀) := by gcongr
    _ = 4*(S.R^2*S.W S.t₀)*((n:ℝ)^(2*S.b)*(n:ℝ)^g) := by ring
    _ = 4*(S.R^2*S.W S.t₀)*(n:ℝ)^(2*S.b+g) := by rw [Real.rpow_add hn0]
    _ ≤ (n:ℝ)^(1-(2*S.b+g))*(n:ℝ)^(2*S.b+g) := by gcongr
    _ = n := by rw [← Real.rpow_add hn0]; simp

/-- One site of the list is zero, so all sites are at most twice the width. -/
lemma list_sites {l : Ordered.Offers} {n W g : ℝ} (hl : l.allowed n W g) :
    |(l.j:ℝ)| ≤ 2*(4*n^g*W) ∧ ∀ i, |(l.site i:ℝ)| ≤ 2*(4*n^g*W) := by
  obtain ⟨h0,hs⟩ := hl
  have hd : ∀ i, 0 ≤ (l.j:ℝ)-l.site i ∧ (l.j:ℝ)-l.site i ≤ 4*n^g*W := fun i =>
    ⟨sub_nonneg.mpr (by exact_mod_cast (hs i).1.le),(hs i).2.2⟩
  have hw : 0 ≤ 4*n^g*W := (hd ⟨0,l.nonempty⟩).1.trans (hd ⟨0,l.nonempty⟩).2
  have hj : 0 ≤ (l.j:ℝ) ∧ (l.j:ℝ) ≤ 4*n^g*W := by
    rcases h0 with h | ⟨i,h⟩
    · simpa [h] using hw
    · simpa [h] using hd i
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,fun i => abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith [(hd i).1,(hd i).2,hj.1,hj.2]

/-- X03, first output: E:tt-count-tails for the physical family. -/
theorem sizeTails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} (h : Clocks P N) (α : ℝ)
    {S : Shells.Variables.Scales} {v : ℝ → ℝ} (hS : S.Physical v) {ζ g η : ℝ} (hζ : 0 < ζ)
    (hη : 0 < η) (hb : η ≤ 1-2*S.b) (hg : g ≤ η/4) (good : Set Ω) :
    (priceFamily N B α (fun n => S.W n) ζ g good).SizeTails P := by
  refine ⟨1/32,2000,by norm_num,by norm_num,?_⟩
  filter_upwards [list_width hS hη hb hg,
    ((tendsto_rpow_atTop hζ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with n hw hz h1 l hl y hy
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h1
  have h2 : 2*(n:ℝ) ≤ (n:ℝ)^(1+ζ) := by
    rw [Real.rpow_add (by linarith),Real.rpow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left hz (by linarith)
  let T : Time := ((n:ℝ)^(1+ζ)).toNNReal
  have hT : (T:ℝ) = (n:ℝ)^(1+ζ) := Real.coe_toNNReal _ (by linarith)
  obtain ⟨hj,hs⟩ := list_sites (n := n) (W := S.W n) (g := g) hl
  have ht := Sizes.size_tail (P := P) h B (T := T) (by rw [hT]; linarith) (l := l)
    (by rw [hT]; linarith) (fun i => by rw [hT]; linarith [hs i]) hy
  refine (measure_mono ?_).trans ht
  intro ω hω
  simp only [Family.N,priceFamily,mem_ofPred_eq] at hω ⊢
  split_ifs at hω with hG
  · rw [hT]; exact hω
  · linarith

end TetrominoDeposition.Exchange
