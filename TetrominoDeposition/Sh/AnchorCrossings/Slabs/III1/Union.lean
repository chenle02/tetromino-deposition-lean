/-
Le Chen. III.1, Chapter 20. Adapted from Ring/Join/Union.lean and Based.lean for the
square word length.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Pair
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Middle

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Slab.III1
open Graphical Cell
open Ring.Join hiding Selector pair_route_cost linkOK RouteJoin route_of_good tuples_fail tt_route_at
universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

omit [IsProbabilityMeasure P] in
/-- A family of links: finitely many tuples (s, top, x, y), each within the range of the
one-pair estimate at parameter u' (`pair_route_cost` in the form `hpair`). Except with
probability ≤ |T| Cst e^{−u'}, every link has a route of cost ≤ K B(top−s) u'^k. -/
lemma tuples_fail {v K Cst ts D k u' : ℝ} {B : ℝ → ℝ}
    (hpair : ∀ (u t : ℝ) (top s : Time) (x y : ℤ), 1 ≤ u → u * ts ≤ t → t ≤ (top : ℝ) →
      (s : ℝ) + t = top → |(y : ℝ) - x| ≤ D * B t ^ 2 →
        P {ω | ¬ ∃ cs r, Route (N ω) (marks (M ω)) s x (Ioc s top) cs y r ∧
            v * t - (cs.length : ℝ) ≤ K * B t * u ^ k} ≤ ENNReal.ofReal (Cst * exp (-u)))
    (hu : 1 ≤ u') (T : Finset (Time × Time × ℤ × ℤ))
    (hT : ∀ τ ∈ T, τ.1 ≤ τ.2.1 ∧ u' * ts ≤ (τ.2.1 : ℝ) - τ.1 ∧
      |(τ.2.2.2 : ℝ) - τ.2.2.1| ≤ D * B ((τ.2.1 : ℝ) - τ.1) ^ 2) :
    P {ω | ∃ τ ∈ T, ¬ ∃ cs r, Route (N ω) (marks (M ω)) τ.1 τ.2.2.1 (Ioc τ.1 τ.2.1) cs
        τ.2.2.2 r ∧ v * ((τ.2.1 : ℝ) - τ.1) - (cs.length : ℝ) ≤ K * B ((τ.2.1 : ℝ) - τ.1) * u' ^ k} ≤
      T.card * ENNReal.ofReal (Cst * exp (-u')) := by
  have e : {ω | ∃ τ ∈ T, ¬ ∃ cs r, Route (N ω) (marks (M ω)) τ.1 τ.2.2.1 (Ioc τ.1 τ.2.1) cs
        τ.2.2.2 r ∧ v * ((τ.2.1 : ℝ) - τ.1) - (cs.length : ℝ) ≤ K * B ((τ.2.1 : ℝ) - τ.1) * u' ^ k} =
      ⋃ τ ∈ T, {ω | ¬ ∃ cs r, Route (N ω) (marks (M ω)) τ.1 τ.2.2.1 (Ioc τ.1 τ.2.1) cs
        τ.2.2.2 r ∧ v * ((τ.2.1 : ℝ) - τ.1) - (cs.length : ℝ) ≤ K * B ((τ.2.1 : ℝ) - τ.1) * u' ^ k} := by
    ext ω; simp
  rw [e]
  refine union_card P T _ _ fun τ hτ => ?_
  obtain ⟨h1, h2, h3⟩ := hT τ hτ
  have hs : (τ.1 : ℝ) ≤ τ.2.1 := by exact_mod_cast h1
  exact hpair u' _ τ.2.1 τ.1 τ.2.2.1 τ.2.2.2 hu h2 (by linarith [τ.1.coe_nonneg])
    (by ring) h3

/-- J2 step 7 (e), the L:tt-join clause from a base time o, in route form: for every
D ≥ 1 there are C and k = max (1/(2a)) 1 such that, for 1 ≤ u and C u^k ≤ t, except with
probability ≤ C e^{−u} the clocks are regular and every (s, r, x, y) with o ≤ s, r ≤ o + D t,
t/2 ≤ r − s ≤ 2t and x, y within D W_t of z is joined in route form at cost C B(t) u^k. -/
theorem tt_route_at (hα : 0 < (α : ℝ)) (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ}
    {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) {c Cs t₁ : ℝ}
    {F : Time → Bool → Catalogue × ℝ → ℤ × ℤ}
    (hc : 0 < c) (hCs : 0 < Cs) (hS : Selector.{w} α v B c Cs t₁ F) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ (z u : ℝ) (t o : Time), 1 ≤ u → C * u ^ k ≤ (t : ℝ) →
        P.real {ω | ¬ ∀ (s r : Time) (x y : ℤ), (o : ℝ) ≤ s → (r : ℝ) ≤ o + D * t →
          (t : ℝ) / 2 ≤ (r : ℝ) - s → (r : ℝ) - s ≤ 2 * t →
          |(x : ℝ) - z| ≤ D * B t ^ 2 → |(y : ℝ) - z| ≤ D * B t ^ 2 →
          regular (N ω) ∧ RouteJoin (N ω) (M ω) v s r x y (C * B t * u ^ k)} ≤
          C * Real.exp (-u) := by
  classical
  have ht₀ : 1 ≤ t₀ := hR.1
  have ha : 0 < a := hR.2.1
  have hR1 : 1 ≤ R := hR.2.2.2.2.1
  have hBpos := hR.2.2.2.2.2.1
  have hB0 := hBpos t₀ le_rfl
  set D' := (2 * D + 1) * (8 / 3) + 2 / B t₀ ^ 2 with hD'_def
  have hD'1 : 1 ≤ D' := by
    have : 0 ≤ 2 / B t₀ ^ 2 := by positivity
    linarith
  obtain ⟨K, Cst, ts, hK, hCst, hts, hpair⟩ := pair_route_cost hα h hR hc hCs hS hD'1
  set k₀ := (2 * a)⁻¹ with hk₀
  have hk0 : 0 ≤ k₀ := by positivity
  obtain ⟨S, hS0, hsum⟩ := level_sum ha hk0
  have hα4 : 0 < (α : ℝ) / 4 := by positivity
  obtain ⟨H, hH, hwide⟩ := width_small hR hα4
  set C₂ := max (max (16 * ts) (2 * t₀)) (max (128 / (α : ℝ)) (max H 1)) with hC₂_def
  have c2a : 16 * ts ≤ C₂ := le_trans (le_max_left _ _) (le_max_left _ _)
  have c2b : 2 * t₀ ≤ C₂ := le_trans (le_max_right _ _) (le_max_left _ _)
  have c2c : 128 / (α : ℝ) ≤ C₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have c2d : H ≤ C₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have c2e : 1 ≤ C₂ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hC₂0 : 0 < C₂ := by linarith
  obtain ⟨A, hA0, hAc⟩ := end_cost hR (v := v) hC₂0.le
  set A_D := 37 ^ 2 * 68 ^ 2 * 64 * D ^ 4 with hA_D
  set A_c := 37 ^ 2 * 68 ^ 2 * D ^ 4 with hA_c
  set Cw := (D + 5) * (2 * D * B t₀ ^ 2 + 1) with hCw
  set Cprob := 4 * A_D * Cst + A_c * Cst + 2 * (Cw * (4 * (257 * C₂) ^ 2)) with hCprob
  set Ccost := 2 * K * R * 12 ^ k₀ * S + 2 * K + A with hCcost
  set C := max (max Ccost Cprob) (max (32 * C₂) 1) with hC_def
  have hC1 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCc : Ccost ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCp : Cprob ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC32 : 32 * C₂ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨C, max k₀ 1, by linarith, by positivity, ?_⟩
  intro z u t o hu hCt
  have ho : (0 : ℝ) ≤ o := o.coe_nonneg
  have huk : u ≤ u ^ max k₀ 1 := by
    have := Real.rpow_le_rpow_of_exponent_le hu (le_max_right k₀ 1)
    rwa [Real.rpow_one] at this
  have ht32 : C₂ * u ≤ (t : ℝ) / 32 := by
    have : 32 * C₂ * u ≤ C * u ^ max k₀ 1 :=
      mul_le_mul hC32 huk (by linarith) (by linarith)
    linarith
  have ht : 0 < (t : ℝ) := by
    have := mul_pos hC₂0 (by linarith : (0 : ℝ) < u)
    linarith
  obtain ⟨J, hfit', hlast'⟩ := last_level (k₂ := 1) hC₂0 zero_le_one hu (by rwa [Real.rpow_one])
  have hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j := fun j hj => by
    simpa [Real.rpow_one] using hfit' j hj
  have hlast : levelLen t (J + 1) < C₂ * (u + J + 1) := by
    have := hlast'; rw [Real.rpow_one] at this; push_cast at this; linarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hJge : C₂ ≤ levelLen t J := by
    have := hfit J le_rfl
    have : C₂ ≤ C₂ * (u + J) := le_mul_of_one_le_right hC₂0.le (by linarith)
    linarith
  have hJ1 : 1 ≤ levelLen t J := c2e.trans hJge
  have hreach : B (levelLen t J) ^ 2 + 1 ≤ (α : ℝ) / 4 * levelLen t J := hwide _ (c2d.trans hJge)
  have hsucc : levelLen t (J + 1) = levelLen t J / 8 := levelLen_succ t J
  have h8J : levelLen t J * 8 ^ J * 32 = t := by unfold levelLen; field_simp
  have h2J : (2 : ℝ) ^ J < t := by
    have h1 : (2 : ℝ) ^ J ≤ 8 ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
    have h2 : (8 : ℝ) ^ J < levelLen t J * 8 ^ J * 32 := by
      have : (1 : ℝ) ≤ 8 ^ J := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_right hJ1 (by positivity : (0 : ℝ) ≤ 8 ^ J)
      linarith
    linarith
  have hhJ8 : levelLen t J ≤ 8 * C₂ * (u + J + 1) := by linarith
  have htmax : (t : ℝ) ≤ 256 * C₂ * 8 ^ J * (u + J + 1) := by
    have := mul_le_mul_of_nonneg_left hhJ8 (by positivity : (0 : ℝ) ≤ 32 * 8 ^ J)
    linarith
  have htt₀ : t₀ ≤ t := by
    have := hfit 0 (Nat.zero_le _)
    have : levelLen t 0 ≤ t := by simp only [levelLen]; norm_num; linarith
    have : C₂ ≤ C₂ * (u + ((0 : ℕ) : ℝ)) := le_mul_of_one_le_right hC₂0.le (by simpa using hu)
    linarith
  -- the families
  set ρ := D * B t ^ 2 with hρ
  let badL : Finset (Time × Time × ℤ × ℤ) → ℝ → Set Ω := fun T u' =>
    {ω | ∃ τ ∈ T, ¬ ∃ cs r, Route (N ω) (marks (M ω)) τ.1 τ.2.2.1 (Ioc τ.1 τ.2.1) cs
        τ.2.2.2 r ∧ v * ((τ.2.1 : ℝ) - τ.1) - (cs.length : ℝ) ≤ K * B ((τ.2.1 : ℝ) - τ.1) * u' ^ k₀}
  let badW : Finset (Time × ℤ × ℤ) → Set Ω := fun E =>
    {ω | ∃ τ ∈ E, ¬ ∃ cs q, Route (N ω) (marks (M ω)) τ.1 τ.2.1 (Ioc τ.1 (τ.1 + walkLen t J)) cs
        τ.2.2 q ∧ 0 ≤ q}
  set E0 := {ω | ¬ regular (N ω)} with hE0
  set Bad := E0 ∪ (⋃ j ∈ Finset.range J, badL (topLinksAt o D t z ρ ts D' B u j) (12 * (u + j))) ∪
    (⋃ j ∈ Finset.range J, badL (botLinksAt o D t z ρ ts D' B u j) (12 * (u + j))) ∪
    badL (centralLinksAt o D t z ρ ts D' B u) u ∪ badW (topWalksAt o D t z ρ B J) ∪
    badW (botWalksAt o D t z ρ B J) with hBad
  -- off Bad, everything is joined
  have hsub : {ω | ¬ ∀ (s r : Time) (x y : ℤ), (o : ℝ) ≤ s → (r : ℝ) ≤ o + D * t →
      (t : ℝ) / 2 ≤ (r : ℝ) - s → (r : ℝ) - s ≤ 2 * t →
      |(x : ℝ) - z| ≤ D * B t ^ 2 → |(y : ℝ) - z| ≤ D * B t ^ 2 →
      regular (N ω) ∧ RouteJoin (N ω) (M ω) v s r x y (C * B t * u ^ max k₀ 1)} ⊆ Bad := by
    intro ω hω
    by_contra hnot
    apply hω
    have hreg : regular (N ω) := by
      by_contra hc; exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc)))))
    have gT : ∀ j ∈ Finset.range J, ∀ τ ∈ topLinksAt o D t z ρ ts D' B u j,
        linkOK (N ω) (marks (M ω)) v K k₀ (12 * (u + j)) B τ := fun j hj τ hτ => by
      by_contra hc
      exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, τ, hτ, hc⟩))))))
    have gB : ∀ j ∈ Finset.range J, ∀ τ ∈ botLinksAt o D t z ρ ts D' B u j,
        linkOK (N ω) (marks (M ω)) v K k₀ (12 * (u + j)) B τ := fun j hj τ hτ => by
      by_contra hc
      exact hnot (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, τ, hτ, hc⟩)))))
    have gC : ∀ τ ∈ centralLinksAt o D t z ρ ts D' B u,
        linkOK (N ω) (marks (M ω)) v K k₀ u B τ := fun τ hτ => by
      by_contra hc
      exact hnot (Or.inl (Or.inl (Or.inr ⟨τ, hτ, hc⟩)))
    have wT : ∀ τ ∈ topWalksAt o D t z ρ B J, ∃ cs q, Route (N ω) (marks (M ω)) τ.1 τ.2.1
        (Ioc τ.1 (τ.1 + walkLen t J)) cs τ.2.2 q ∧ 0 ≤ q := fun τ hτ => by
      by_contra hc
      exact hnot (Or.inl (Or.inr ⟨τ, hτ, hc⟩))
    have wB : ∀ τ ∈ botWalksAt o D t z ρ B J, ∃ cs q, Route (N ω) (marks (M ω)) τ.1 τ.2.1
        (Ioc τ.1 (τ.1 + walkLen t J)) cs τ.2.2 q ∧ 0 ≤ q := fun τ hτ => by
      by_contra hc
      exact hnot (Or.inr ⟨τ, hτ, hc⟩)
    intro s r x y hos hr h1 h2 hx hy
    have j := route_of_good hR (K := K) (k := k₀) (m := M ω) hD hts c2a c2b hu ht hfit le_rfl
      (fun j hj τ hτ => gT j (Finset.mem_range.mpr hj) τ hτ)
      (fun j hj τ hτ => gB j (Finset.mem_range.mpr hj) τ hτ) gC wT wB ho hos hr h1 h2 hx hy
    refine ⟨hreg, j.mono ?_⟩
    have hA := hAc u t (levelLen t J) J hu htt₀ h2J hhJ8
    have hsum' := hsum t u
    refine (total_cost hR hK c2b hu ht hfit (hsum' · ht hu) hA h1 h2).trans ?_
    have hBt := (hBpos t htt₀).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCc hBt)
      (Real.rpow_nonneg (by linarith) _)
  -- the bounds
  have bE0 : P E0 = 0 := by
    have := regular_ae (P := P) (N := N) h.1
    rw [ae_iff] at this
    simpa [hE0] using this
  have bL : ∀ (T : Finset (Time × Time × ℤ × ℤ)) (u' : ℝ), 1 ≤ u' →
      (∀ τ ∈ T, linkCond ts D' B u' τ) → P (badL T u') ≤ T.card * ENNReal.ofReal (Cst * exp (-u')) :=
    fun T u' hu' hT => tuples_fail hpair hu' T hT
  have memL : ∀ {T' : Finset (Time × Time × ℤ × ℤ)} {u' : ℝ},
      ∀ τ ∈ T'.filter (linkCond ts D' B u'), linkCond ts D' B u' τ :=
    fun τ hτ => (Finset.mem_filter.mp hτ).2
  have cardL : ∀ j < J, ((topLinksAt o D t z ρ ts D' B u j).card : ℝ) ≤ A_D * 8 ^ (4 * j) ∧
      ((botLinksAt o D t z ρ ts D' B u j).card : ℝ) ≤ A_D * 8 ^ (4 * j) := fun j hj => by
    have hj1 : t₀ ≤ levelLen t (j + 1) := by
      have := hfit (j + 1) hj
      have : C₂ ≤ C₂ * (u + (j + 1 : ℕ)) :=
        le_mul_of_one_le_right hC₂0.le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
    exact level_card_at hR hD ht j hj1
  have toReal_bound : ∀ (n : ℕ) (x y : ℝ), 0 ≤ x → (n : ℝ) ≤ y →
      (n : ℝ≥0∞) * ENNReal.ofReal x ≤ ENNReal.ofReal (y * x) := fun n x y hx hn => by
    rw [ENNReal.ofReal_mul (by linarith [Nat.cast_nonneg (α := ℝ) n]), ← ENNReal.ofReal_natCast]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hn) (by simp)
  have levels : ∀ (T : ℕ → Finset (Time × Time × ℤ × ℤ)),
      (∀ j < J, ((T j).card : ℝ) ≤ A_D * 8 ^ (4 * j)) →
      (∀ j < J, ∀ τ ∈ T j, linkCond ts D' B (12 * (u + j)) τ) →
      P (⋃ j ∈ Finset.range J, badL (T j) (12 * (u + j))) ≤
        ENNReal.ofReal (2 * A_D * Cst * exp (-u)) := fun T hcard hcond => by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ j ∈ Finset.range J, P (badL (T j) (12 * (u + j)))
        ≤ ∑ j ∈ Finset.range J, ENNReal.ofReal (A_D * 8 ^ (4 * j) * (Cst * exp (-(12 * (u + j))))) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := Finset.mem_range.mp hj
          refine (bL (T j) _ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (hcond j hj')).trans ?_
          exact toReal_bound _ _ _ (by positivity) (hcard j hj')
      _ = ENNReal.ofReal (∑ j ∈ Finset.range J, A_D * 8 ^ (4 * j) * (Cst * exp (-(12 * (u + j))))) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
      _ ≤ ENNReal.ofReal (2 * A_D * Cst * exp (-u)) :=
          ENNReal.ofReal_le_ofReal (level_fail (by positivity) hCst (by linarith) J)
  have bT := levels (fun j => topLinksAt o D t z ρ ts D' B u j) (fun j hj => (cardL j hj).1)
    (fun j _ τ hτ => memL τ hτ)
  have bB := levels (fun j => botLinksAt o D t z ρ ts D' B u j) (fun j hj => (cardL j hj).2)
    (fun j _ τ hτ => memL τ hτ)
  have bC : P (badL (centralLinksAt o D t z ρ ts D' B u) u) ≤ ENNReal.ofReal (A_c * Cst * exp (-u)) := by
    refine (bL _ u hu fun τ hτ => memL τ hτ).trans ?_
    have h0 : t₀ ≤ levelLen t 0 := by
      have := hfit 0 (Nat.zero_le _)
      have : C₂ ≤ C₂ * (u + ((0 : ℕ) : ℝ)) := le_mul_of_one_le_right hC₂0.le (by simpa using hu)
      linarith
    have := toReal_bound _ (Cst * exp (-u)) _ (by positivity) (central_card_at (o := o) (z := z) (ts := ts)
      (D' := D') (u := u) hR hD ht h0)
    rwa [show A_c * (Cst * exp (-u)) = A_c * Cst * exp (-u) by ring] at this
  -- the walks
  have hwl : (walkLen t J : ℝ) = levelLen t J / 2 := Real.coe_toNNReal _ (by linarith)
  have hwl0 : 0 < walkLen t J := by
    rw [← NNReal.coe_pos, hwl]; linarith
  have hfrac : (((fraction α * walkLen t J : ℝ≥0)) : ℝ) = (α : ℝ) * (levelLen t J / 2) := by
    rw [NNReal.coe_mul, hwl]; rfl
  have hMJ := mesh_bounds B t J
  have hMpos : (0 : ℤ) < mesh B t J := by have := hMJ.1; omega
  have walkE : ∀ x : ℤ, |((gridSite (mesh B t J) x : ℤ) : ℝ) - x| ≤
      (((fraction α * walkLen t J : ℝ≥0)) : ℝ) / 2 := fun x => by
    obtain ⟨n1, n2⟩ := gridSite_near hMpos x
    have r1 : (0 : ℝ) ≤ x - gridSite (mesh B t J) x := by exact_mod_cast n1
    have r2 : (x : ℝ) - gridSite (mesh B t J) x < mesh B t J := by exact_mod_cast n2
    rw [hfrac, abs_sub_comm, abs_of_nonneg r1]
    linarith [hMJ.2]
  have walkE' : ∀ x : ℤ, |(x : ℝ) - ((gridSite (mesh B t J) x : ℤ) : ℝ)| ≤
      (((fraction α * walkLen t J : ℝ≥0)) : ℝ) / 2 := fun x => by
    rw [abs_sub_comm]; exact walkE x
  have hexp : ENNReal.ofReal (exp (-((((fraction α * walkLen t J : ℝ≥0)) : ℝ) / 8))) ≤
      ENNReal.ofReal (exp (-((α : ℝ) / 16 * C₂ * (u + J)))) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hfrac]
    have := mul_le_mul_of_nonneg_left (hfit J le_rfl) (by positivity : (0 : ℝ) ≤ (α : ℝ) / 16)
    linarith
  obtain ⟨wc1, wc2⟩ := walk_count_at (z := z) hR hD htt₀ hJ1
  have hκ : 8 ≤ (α : ℝ) / 16 * C₂ := by
    have := (div_le_iff₀ hα).mp c2c
    linarith
  have hend := end_sum c2e (by linarith) ht.le htmax hκ
  have walkB : ∀ E : Finset (Time × ℤ × ℤ), ((E.card : ℝ) ≤ Cw * (1 + t) ^ 2) →
      (∀ τ ∈ E, |(τ.2.2 : ℝ) - τ.2.1| ≤ (((fraction α * walkLen t J : ℝ≥0)) : ℝ) / 2) →
      P (badW E) ≤ ENNReal.ofReal (Cw * (4 * (257 * C₂) ^ 2) * exp (-u)) := fun E hE hd => by
    refine (walks_fail h hwl0 E hd).trans ?_
    refine (mul_le_mul_of_nonneg_left hexp (by simp)).trans ?_
    refine (toReal_bound _ _ _ (by positivity) hE).trans (ENNReal.ofReal_le_ofReal ?_)
    have hCw0 : 0 ≤ Cw := by positivity
    calc Cw * (1 + t) ^ 2 * exp (-((α : ℝ) / 16 * C₂ * (u + J)))
        = Cw * ((1 + t) ^ 2 * exp (-((α : ℝ) / 16 * C₂ * (u + J)))) := by ring
      _ ≤ Cw * (4 * (257 * C₂) ^ 2 * exp (-u)) := mul_le_mul_of_nonneg_left hend hCw0
      _ = Cw * (4 * (257 * C₂) ^ 2) * exp (-u) := by ring
  have bWT := walkB (topWalksAt o D t z ρ B J) (by simpa [hCw] using wc1) (fun τ hτ => by
    simp only [topWalksAt, Finset.mem_image] at hτ
    obtain ⟨p, -, rfl⟩ := hτ
    exact walkE p.2)
  have bWB := walkB (botWalksAt o D t z ρ B J) (by simpa [hCw] using wc2) (fun τ hτ => by
    simp only [botWalksAt, Finset.mem_image] at hτ
    obtain ⟨p, -, rfl⟩ := hτ
    exact walkE' p.2)
  -- the sum
  have hPB : P Bad ≤ ENNReal.ofReal (Cprob * exp (-u)) := by
    have e : Cprob * exp (-u) = 2 * A_D * Cst * exp (-u) + 2 * A_D * Cst * exp (-u) +
        A_c * Cst * exp (-u) + Cw * (4 * (257 * C₂) ^ 2) * exp (-u) +
        Cw * (4 * (257 * C₂) ^ 2) * exp (-u) := by rw [hCprob]; ring
    rw [e, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_union_le _ _).trans (add_le_add ?_ bWB)
    refine (measure_union_le _ _).trans (add_le_add ?_ bWT)
    refine (measure_union_le _ _).trans (add_le_add ?_ bC)
    refine (measure_union_le _ _).trans (add_le_add ?_ bB)
    refine (measure_union_le _ _).trans ?_
    rw [bE0, zero_add]
    exact bT
  have hP := (measure_mono hsub).trans hPB
  calc P.real _ ≤ Cprob * exp (-u) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hP
    _ ≤ C * exp (-u) := mul_le_mul_of_nonneg_right hCp (Real.exp_pos _).le

end TetrominoDeposition.Sh.Crossing.Slab.III1
