/-
Le Chen. The recursion for the time near a tie, from the slab lemma and the redraw. Book,
Chapter 15.
-/
module

public import TetrominoDeposition.Cell.ContactSurgeryTarget
public import TetrominoDeposition.Cell.ContactSplit
public import TetrominoDeposition.Cell.ContactTimes

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements Competition Redraw SpatialTest Slab

universe u

namespace ContactSurgery

/-- A power of h is absorbed by the exponential of a small power. -/
lemma poly_exp (Q : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 1 ≤ h → h^Q ≤ C * Real.exp (h^d) := by
  let m := ⌈Q/d⌉₊
  refine ⟨m.factorial,by exact_mod_cast m.factorial_pos,fun h hh => ?_⟩
  have h0 : 0 ≤ h := by linarith
  have hQ : Q ≤ d*m := by
    have := (div_le_iff₀ hd).1 (Nat.le_ceil (Q/d))
    linarith
  have e : h^(d*m) = (h^d)^m := by rw [Real.rpow_mul h0, Real.rpow_natCast]
  have k := Real.pow_div_factorial_le_exp (h^d) (by positivity) m
  rw [div_le_iff₀ (by positivity)] at k
  calc h^Q ≤ h^(d*m) := Real.rpow_le_rpow_of_exponent_le hh hQ
    _ ≤ _ := by rw [e]; linarith

/-- The short times and the marked times, with all their factors. -/
lemma budget {C₅ L P₀ C d : ℝ} (hC₅ : 1 ≤ C₅) (hL : 1 ≤ L) (hC : 0 ≤ C) (hd : 0 < d) (p : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ h R K z x : ℝ, 1 ≤ h → 0 ≤ R → R ≤ h^P₀ → 0 ≤ K → K ≤ 3*C₅*R^2 →
      0 ≤ x → x ≤ 9*L*h → z ≤ C*h^d →
      R * (3*h * (1+h)^p) + K / Real.exp (-z) * (x * (R * (3*x * (1+x)^p))) ≤
        A * Real.exp (A * h^d) := by
  obtain ⟨C₁,hC₁,g⟩ := poly_exp (3*P₀) hd
  obtain ⟨C₂,hC₂,g'⟩ := poly_exp (P₀+1+p) hd
  obtain ⟨C₃,hC₃,g₃⟩ := poly_exp (3*P₀+2+p) hd
  let B := 3*2^p*C₂ + 9*C₅*(9*L)^2*(10*L)^p*C₃
  refine ⟨max 1 (max B (1+C)),le_max_left _ _,?_⟩
  intro h R K z x hh hR hR' hK hK' hx hx' hz
  have h0 : 0 < h := by linarith
  have hB : 0 ≤ B := by positivity
  have hy : 0 ≤ h^d := by positivity
  have hP : 0 ≤ h^P₀ := by positivity
  have hLh : 1 ≤ L*h := one_le_mul_of_one_le_of_one_le hL hh
  have hE : 1 ≤ Real.exp (C*h^d) := Real.one_le_exp (by positivity)
  have t₁ : R * (3*h * (1+h)^p) ≤ 3*2^p*C₂ * Real.exp (h^d) := by
    calc R * (3*h * (1+h)^p) ≤ h^P₀ * (3*h * (2*h)^p) := by gcongr; linarith
      _ = 3*2^p * h^(P₀+1+p) := by
        rw [Real.rpow_add h0, Real.rpow_add h0, Real.rpow_one, Real.rpow_natCast, mul_pow]; ring
      _ ≤ 3*2^p * (C₂ * Real.exp (h^d)) := by gcongr; exact g' h hh
      _ = _ := by ring
  have t₂ : K / Real.exp (-z) * (x * (R * (3*x * (1+x)^p))) ≤
      9*C₅*(9*L)^2*(10*L)^p*C₃ * Real.exp (h^d) * Real.exp (C*h^d) := by
    have e₁ : K / Real.exp (-z) ≤ 3*C₅*(h^P₀)^2 * Real.exp (C*h^d) := by
      rw [Real.exp_neg, div_inv_eq_mul]
      have : K ≤ 3*C₅*(h^P₀)^2 := hK'.trans (by gcongr)
      gcongr
    have e₂ : x * (R * (3*x * (1+x)^p)) ≤ 9*L*h * (h^P₀ * (3*(9*L*h) * (10*L*h)^p)) := by
      gcongr
      linarith
    calc _ ≤ 3*C₅*(h^P₀)^2 * Real.exp (C*h^d) *
          (9*L*h * (h^P₀ * (3*(9*L*h) * (10*L*h)^p))) := by gcongr
      _ = 9*C₅*(9*L)^2*(10*L)^p * h^(3*P₀+2+p) * Real.exp (C*h^d) := by
        rw [Real.rpow_add h0, Real.rpow_add h0, Real.rpow_natCast,
          show 3*P₀ = P₀*(3:ℕ) by push_cast; ring, Real.rpow_mul h0.le, Real.rpow_natCast,
          show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast, mul_pow (10*L) h p]
        ring
      _ ≤ 9*C₅*(9*L)^2*(10*L)^p * (C₃ * Real.exp (h^d)) * Real.exp (C*h^d) := by
        gcongr
        exact g₃ h hh
      _ = _ := by ring
  have t₃ : 3*2^p*C₂ * Real.exp (h^d) ≤ 3*2^p*C₂ * Real.exp (h^d) * Real.exp (C*h^d) :=
    le_mul_of_one_le_right (by positivity) hE
  have fin : B * Real.exp ((1+C)*h^d) ≤
      max 1 (max B (1+C)) * Real.exp (max 1 (max B (1+C)) * h^d) := by
    gcongr
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine le_trans ?_ fin
  rw [show (1+C)*h^d = h^d + C*h^d by ring, Real.exp_add]
  calc _ ≤ 3*2^p*C₂ * Real.exp (h^d) * Real.exp (C*h^d) +
        9*C₅*(9*L)^2*(10*L)^p*C₃ * Real.exp (h^d) * Real.exp (C*h^d) :=
        add_le_add (t₁.trans t₃) t₂
    _ = _ := by ring

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

omit [IsProbabilityMeasure μ] in
/-- The sum over the failed tests with weaker constants. -/
lemma fail_mono {t : Time} {n p : ℕ} {A₀ D D' c c' c₀ h om : ℝ} (hc₀ : 0 < c₀) (hD : 1/c₀ ≤ D)
    (hDD : D ≤ D') (hcc : c ≤ c') :
    ENNReal.ofReal A₀ * ∑' l : ℕ, (if c₀ * h ≤ (2:ℝ)^l then
        ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * (1-om)))) *
          contactTime μ N M t n p (D * 2^l) else 0) ≤
      ENNReal.ofReal A₀ * ∑' l : ℕ, (if h ≤ D' * 2^l then
        ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1-om)))) *
          contactTime μ N M t n p (D' * 2^l) else 0) := by
  refine mul_le_mul_right (tsum_le_tsum fun l => ?_) _
  dsimp only
  have h2 : (0:ℝ) < 2^l := by positivity
  by_cases k : c₀ * h ≤ (2:ℝ)^l
  · have k' : h ≤ D' * 2^l := by
      calc h = 1/c₀ * (c₀*h) := by field_simp
        _ ≤ 1/c₀ * 2^l := by gcongr
        _ ≤ D' * 2^l := by gcongr; exact hD.trans hDD
    rw [ite_eq_left k, ite_eq_left k']
    gcongr
    exact ContactTimes.time_mono p (by gcongr)
  · rw [ite_eq_right k]
    exact bot_le

end ContactSurgery

open ContactSurgery ContactMarks ContactCost ContactTimes

theorem recursionFromSurgery : RecursionFromSurgery.{u} := by
  intro α hα hslab hredraw
  obtain ⟨I,η,C₃,C₅,-,hη,hη1,-,hC₅,hslab⟩ := hslab
  refine ⟨η,hη,hη1,fun om hom hom' p => ?_⟩
  have hom1 : om < 1 := by linarith
  obtain ⟨P₀,hP₀,hslab⟩ := hslab om hom hom1
  have hL1 : (1:ℝ) ≤ 10^4*(9*C₅+3) := by linarith
  obtain ⟨c₀,K,c,C,H,hc₀,hK,hc,hC,hH,hslab⟩ := hslab (10^4*(9*C₅+3)) (6*C₅) hL1 (by linarith)
  obtain ⟨A₁,D₁,c₁,hA₁,hD₁,hD₁',hc₁,cost₁⟩ := hredraw om hom hom1 1 1 ((α:ℝ)/2) one_pos le_rfl
    (by positivity)
  obtain ⟨A₂,D₂,c₂,hA₂,hD₂,hD₂',hc₂,cost₂⟩ := hredraw om hom hom1 c₀ K c hc₀ hK hc
  set L : ℝ := 10^4*(9*C₅+3) with hLdef
  obtain ⟨A,hA,hbudget⟩ := budget (P₀ := P₀) (C := 1.2*C) (d := 1-η) hC₅ hL1 (by linarith)
    (by linarith) p
  refine ⟨A+(A₁+A₂),max D₁ D₂,min c₁ c₂,H,by linarith,hD₁.trans (le_max_left _ _),
    lt_min hc₁ hc₂,hH,?_⟩
  intro Ω _ μ _ N M hm t ht n hn h hh
  have hh1 : 1 ≤ h := hH.trans hh
  have hy : (1:ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨b,w,ℓ,k,hlen,hk,hR,hslab⟩ := hslab h hh
  obtain ⟨hb,hb1,-,-,hw,hℓ,hLb,hLb',-,hI⟩ := hlen
  dsimp only at hR hslab
  have hRr : ((((k*ℓ : ℕ) : Time) + (3*h+5).toNNReal : Time) : ℝ) = k*ℓ + (3*h+5) := by
    rw [NNReal.coe_add, NNReal.coe_natCast, Nat.cast_mul,
      Real.coe_toNNReal _ (show 0 ≤ 3*h+5 by linarith)]
  set R : Time := ((k*ℓ : ℕ) : Time) + (3*h+5).toNNReal with hRdef
  let m₀ := ⌊4*b*ℓ⌋₊
  let K₀ := k * (2*⌊C₅ * (k * ℓ + h)⌋₊ + 1)
  let z := 1.2 * ℓ * I b
  have hT := PriceCounts.one_le_scale hm ht n p
  set T := scale μ N M t n p with hTdef
  -- the sums of the failed tests at one time
  let F := fun (A₀ D c' c₀ : ℝ) (a : ℤ) (s : ℝ) => ENNReal.ofReal A₀ * ∑' l : ℕ,
    (if c₀ * h ≤ (2:ℝ)^l then ENNReal.ofReal (Real.exp (-c' * (2:ℝ)^((l:ℝ) * (1-om)))) *
      μ {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a (D * 2^l)} else 0)
  let V := fun (a : ℤ) (s : ℝ) => ENNReal.ofReal (K₀ / Real.exp (-z)) *
    ∑ m ∈ Finset.range (m₀+1), μ {ω | (clocksOf N M ω,s) ∈ lastTimes t n a m R}
  have fixed : ∀ (a : ℤ) (s : Time), R ≤ s → s < t →
      μ {ω | Contact (N ω) (marks (M ω)) t s n a h} ≤
        V a s + (F A₁ D₁ c₁ 1 a s + F A₂ D₂ c₂ c₀ a s) := by
    intro a s hRs hst
    have hhs : h.toNNReal ≤ s := by
      refine le_trans ?_ hRs
      rw [← NNReal.coe_le_coe, hRr, Real.coe_toNNReal _ (by linarith)]
      have : (0:ℝ) ≤ k*ℓ := by positivity
      linarith
    have h0 : 0 < s := (Real.toNNReal_pos.2 (by linarith)).trans_le hhs
    have hs₁ : (s:ℝ) ≤ (s - h.toNNReal : Time) + (3*h+5) := by
      have g : s ≤ (s - h.toNNReal) + h.toNNReal := le_tsub_add
      have g : (s:ℝ) ≤ (s - h.toNNReal : Time) + (h.toNNReal:ℝ) := by exact_mod_cast g
      rw [Real.coe_toNNReal _ (by linarith)] at g
      linarith
    choose lev u z' Fs W hlist hWs hae using
      hslab Ω μ N M hm s (s - h.toNNReal) hRs tsub_le_self hs₁
    choose lw hwait using fun i : ℤ => ContactWait.wait_list hm hh1 hhs i hom
    have split := ContactSplit.time_split hm s t n a (h := h) (ε := Real.exp (-z)) (R := R)
      (K := K₀) (m₀ := m₀) (fun i => ContactWait.silentAt s h.toNNReal i)
      (fun i => failed s (fun _ => univ) (Fs i)) (Real.exp_pos _) fun i =>
        site_cost hm hα hC₅ le_rfl hh1 hb hb1 hℓ hw hLb hLb' hRs hst hy a i
          (fun j hj x => (hWs i j hj x).2) (hae i)
    refine split.trans (add_le_add le_rfl (add_le_add ?_ ?_))
    · simp only [F, Real.toNNReal_coe]
      refine ContactSplit.failed_sum hm hst.le hy a _ fun i => ?_
      have := cost₁ Ω μ N M hm t s h0 hst.le n hn a i h hh1 _ _ _ _ _ (hwait i)
        (cutGate t s n a i) (cutGate_meas t s n a i)
      rwa [ContactWait.wait_failed] at this
    · simp only [F, Real.toNNReal_coe]
      exact ContactSplit.failed_sum hm hst.le hy a _ fun i =>
        cost₂ Ω μ N M hm t s h0 hst.le n hn a i h hh1 _ _ _ _ _ (hlist i)
          (cutGate t s n a i) (cutGate_meas t s n a i)
  -- the short and the long times
  let S := Ioc (0:ℝ) t ∩ Iic (R:ℝ)
  have hS : MeasurableSet S := measurableSet_Ioc.inter measurableSet_Iic
  have hSv : volume S ≤ ENNReal.ofReal R := by
    refine (measure_mono (show S ⊆ Ioc (0:ℝ) R from fun s hs => ⟨hs.1.1,hs.2⟩)).trans ?_
    rw [Real.volume_Ioc, sub_zero]
  have hLm : ∀ (a : ℤ) (m : ℕ),
      Measurable fun s : ℝ => μ {ω | (clocksOf N M ω,s) ∈ lastTimes t n a m R} := fun a m =>
    measurable_measure_prodMk_right (((((clocks_meas hm).comp measurable_fst).prodMk
      measurable_snd) : Measurable fun q : Ω × ℝ => (clocksOf N M q.1,q.2))
        (lastTimes_meas t n a m R))
  have hVm : ∀ a, Measurable (V a) := fun a =>
    (Finset.measurable_fun_sum _ fun m _ => hLm a m).const_mul _
  have hFm : ∀ A₀ D c' c₀ a, AEMeasurable (F A₀ D c' c₀ a) (volume.restrict (Ioc (0:ℝ) t)) := by
    intro A₀ D c' c₀ a
    refine (AEMeasurable.tsum fun l => ?_).const_mul _
    split
    · exact (PriceCounts.contact_time_meas hm t hn a _).const_mul _
    · exact aemeasurable_const
  have parts : ∀ a : ℤ, ∫⁻ s in Ioc (0:ℝ) t,
      μ {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a h} ≤
      (∫⁻ s in S, μ {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a h}) +
        ((∫⁻ s in Ioc (0:ℝ) t, V a s) + ((∫⁻ s in Ioc (0:ℝ) t, F A₁ D₁ c₁ 1 a s) +
          ∫⁻ s in Ioc (0:ℝ) t, F A₂ D₂ c₂ c₀ a s)) := by
    intro a
    rw [← lintegral_add_left' (hFm A₁ D₁ c₁ 1 a), ← lintegral_add_left (hVm a),
      ← lintegral_inter_add_sdiff _ (Ioc (0:ℝ) t) (measurableSet_Iic (a := (R:ℝ)))]
    refine add_le_add le_rfl ?_
    refine le_trans (setLIntegral_mono_ae' (measurableSet_Ioc.diff measurableSet_Iic) ?_)
      (lintegral_mono_set sdiff_subset)
    have hne : ∀ᵐ s : ℝ, s ≠ t := by
      rw [ae_iff]; simp
    filter_upwards [hne] with s hs hsS
    have hs0 := hsS.1.1
    have e : ((s.toNNReal : Time) : ℝ) = s := Real.coe_toNNReal _ hs0.le
    have := fixed a s.toNNReal (by
      rw [← NNReal.coe_le_coe, e]; exact (not_le.1 hsS.2).le) (by
      rw [← NNReal.coe_lt_coe, e]; exact lt_of_le_of_ne hsS.1.2 hs)
    rwa [e] at this
  have total : contactTime μ N M t n p h ≤
      ENNReal.ofReal R * ENNReal.ofReal (3*h * (1+h)^p * T) +
        (ENNReal.ofReal (K₀ / Real.exp (-z)) * ∑ m ∈ Finset.range (m₀+1), ENNReal.ofReal R *
            ENNReal.ofReal (3*((m₀+1 : ℕ):ℝ) * (1+((m₀+1 : ℕ):ℝ))^p * T) +
          (ENNReal.ofReal A₁ * ∑' l : ℕ, (if 1 * h ≤ (2:ℝ)^l then
              ENNReal.ofReal (Real.exp (-c₁ * (2:ℝ)^((l:ℝ) * (1-om)))) *
                contactTime μ N M t n p (D₁ * 2^l) else 0) +
            ENNReal.ofReal A₂ * ∑' l : ℕ, (if c₀ * h ≤ (2:ℝ)^l then
              ENNReal.ofReal (Real.exp (-c₂ * (2:ℝ)^((l:ℝ) * (1-om)))) *
                contactTime μ N M t n p (D₂ * 2^l) else 0))) := by
    have step : contactTime μ N M t n p h ≤ ∑' a : ℤ, weight p a *
        ((∫⁻ s in S, μ {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a h}) +
          ((∫⁻ s in Ioc (0:ℝ) t, V a s) + ((∫⁻ s in Ioc (0:ℝ) t, F A₁ D₁ c₁ 1 a s) +
            ∫⁻ s in Ioc (0:ℝ) t, F A₂ D₂ c₂ c₀ a s))) :=
      tsum_le_tsum fun a => mul_le_mul_right (parts a) _
    refine step.trans ?_
    simp only [mul_add]
    rw [tsum_add, tsum_add, tsum_add]
    refine add_le_add ?_ (add_le_add ?_ (add_le_add ?_ ?_))
    · exact (short_price hm ht hn p hh1 hS inter_subset_left).trans (mul_le_mul_left hSv _)
    · have e : ∀ a : ℤ, weight p a * ∫⁻ s in Ioc (0:ℝ) t, V a s =
          ENNReal.ofReal (K₀ / Real.exp (-z)) * ∑ m ∈ Finset.range (m₀+1), weight p a *
            ∫⁻ s in Ioc (0:ℝ) t, μ {ω | (clocksOf N M ω,s) ∈ lastTimes t n a m R} := by
        intro a
        simp only [V]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun m _ => hLm a m,
          mul_left_comm, Finset.mul_sum]
      rw [tsum_congr e, ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      gcongr with m hm'
      refine marks_price hm ht hn p ?_ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m₀)) _
      exact_mod_cast (Finset.mem_range.1 hm').le
    · exact (failed_price hm hn p A₁ D₁ _ fun l => 1 * h ≤ (2:ℝ)^l).le
    · exact (failed_price hm hn p A₂ D₂ _ fun l => c₀ * h ≤ (2:ℝ)^l).le
  -- the constants
  have hkℓ : (0:ℝ) ≤ k*ℓ := by positivity
  have hR0 : (0:ℝ) ≤ R := R.coe_nonneg
  have hR1 : (1:ℝ) ≤ R := by rw [hRr]; linarith
  have hK₀ : (K₀:ℝ) ≤ 3*C₅*(R:ℝ)^2 := by
    have g₁ : (k:ℝ) ≤ R := by
      have : (k:ℝ) ≤ k*ℓ := le_mul_of_one_le_right k.cast_nonneg (by exact_mod_cast hℓ)
      rw [hRr]; linarith
    have g₂ : (⌊C₅ * (k * ℓ + h)⌋₊:ℝ) ≤ C₅*R := by
      refine (Nat.floor_le (by positivity)).trans ?_
      gcongr
      rw [hRr]; linarith
    have g₃ : 1 ≤ C₅*R := one_le_mul_of_one_le_of_one_le hC₅ hR1
    simp only [K₀]
    push_cast
    calc (k:ℝ) * (2*⌊C₅ * (k * ℓ + h)⌋₊ + 1) ≤ R * (3*(C₅*R)) := by gcongr; linarith
      _ = _ := by ring
  have hm₀ : ((m₀+1 : ℕ):ℝ) ≤ 9*L*h := by
    have g₁ : (m₀:ℝ) ≤ 4*b*ℓ := Nat.floor_le (by positivity)
    have g₂ : 1 ≤ L*h := one_le_mul_of_one_le_of_one_le hL1 hh1
    push_cast
    linarith
  have num := hbudget h R K₀ z ((m₀+1 : ℕ):ℝ) hh1 hR0 hR (Nat.cast_nonneg _) hK₀
    (Nat.cast_nonneg _) hm₀ (by simp only [z]; linarith)
  have hpow : 0 ≤ h^(1-η) := by positivity
  have first : ENNReal.ofReal R * ENNReal.ofReal (3*h * (1+h)^p * T) +
      ENNReal.ofReal (K₀ / Real.exp (-z)) * ∑ m ∈ Finset.range (m₀+1), ENNReal.ofReal R *
        ENNReal.ofReal (3*((m₀+1 : ℕ):ℝ) * (1+((m₀+1 : ℕ):ℝ))^p * T) ≤
      ENNReal.ofReal ((A+(A₁+A₂)) * T * Real.exp ((A+(A₁+A₂)) * h^(1-η))) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hR0, ← ENNReal.ofReal_mul hR0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = (R * (3*h * (1+h)^p) + K₀ / Real.exp (-z) * (((m₀+1 : ℕ):ℝ) *
          (R * (3*((m₀+1 : ℕ):ℝ) * (1+((m₀+1 : ℕ):ℝ))^p)))) * T := by ring
      _ ≤ A * Real.exp (A * h^(1-η)) * T := by gcongr
      _ ≤ (A+(A₁+A₂)) * Real.exp ((A+(A₁+A₂)) * h^(1-η)) * T := by
        gcongr <;> linarith
      _ = _ := by ring
  refine total.trans ?_
  rw [← add_assoc]
  refine add_le_add first ?_
  refine (add_le_add (fail_mono one_pos hD₁' (le_max_left D₁ D₂) (min_le_left c₁ c₂))
    (fail_mono hc₀ hD₂' (le_max_right D₁ D₂) (min_le_right c₁ c₂))).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end TetrominoDeposition.Cell
