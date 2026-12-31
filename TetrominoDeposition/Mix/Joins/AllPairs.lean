/-
Le Chen. Proof of L:mix-a35, `UniformJoins`, from the three inputs of
`JoinsSupply`. The failures of all links and of all ends are summed over the grids, with
constants common to all fractions. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Joins.GridEnds
public import TetrominoDeposition.Mix.JoinsTarget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell Ring.Join
open Ages (Diagram)

universe v

/-- One link of the grids fails with the probability of the one-pair bound. -/
lemma link_fail {t₀ a b R D K Cst ts : ℝ} (hts : t₀ ≤ ts) (hts0 : 0 < ts)
    (pair : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (u t s A : ℝ) (x y : ℤ), 1 ≤ u →
      u * ts ≤ t → 0 ≤ s → IsScale X t A → |(y : ℝ) - x| ≤ D * A ^ 2 →
        X.law {ω | ¬ Linked X s t x y (K * A * u ^ (2 * a)⁻¹) ω} ≤ ENNReal.ofReal (Cst * exp (-u)))
    {S : Type v} [MeasurableSpace S] (X : Diagram S) {B : ℝ → ℝ} (hB : ScaleFn X t₀ a b R B)
    {u : ℝ} (hu : 1 ≤ u) (T : Finset (Time × Time × ℤ × ℤ))
    (hT : ∀ τ ∈ T, linkCond (ts / X.α) D (fun s => B (X.α * s)) u τ) :
    X.law {ω | ∃ τ ∈ T, ¬ linkOK (X.N ω) (marks (X.B ω)) (pace X) (K / X.d) (2 * a)⁻¹ u
      (fun s => B (X.α * s)) τ} ≤ T.card * ENNReal.ofReal (Cst * exp (-u)) := by
  have hα : 0 < (X.α : ℝ) := X.pos
  have hd := X.d_pos
  have e : {ω | ∃ τ ∈ T, ¬ linkOK (X.N ω) (marks (X.B ω)) (pace X) (K / X.d) (2 * a)⁻¹ u
      (fun s => B (X.α * s)) τ} = ⋃ τ ∈ T, {ω | ¬ linkOK (X.N ω) (marks (X.B ω)) (pace X)
        (K / X.d) (2 * a)⁻¹ u (fun s => B (X.α * s)) τ} := by
    ext ω
    simp
  rw [e]
  refine union_card _ T _ _ fun τ hτ => ?_
  obtain ⟨c1, c2, c3⟩ := hT τ hτ
  set p : ℝ := τ.2.1 - τ.1
  have c2' : u * ts ≤ X.α * p := by
    rw [mul_div_assoc', div_le_iff₀ hα] at c2
    linarith
  have ht : t₀ ≤ X.α * p := hts.trans ((le_mul_of_one_le_left hts0.le hu).trans c2')
  have key := pair S X u (X.α * p) (X.α * τ.1) _ τ.2.2.1 τ.2.2.2 hu c2'
    (mul_nonneg hα.le τ.1.coe_nonneg) (hB.2 _ ht).1 c3
  refine (measure_mono ?_).trans key
  rintro ω bad ⟨cs, q, h1, h2⟩
  have e1 : X.physical (X.α * τ.1) = τ.1 := by
    rw [Diagram.physical, mul_div_cancel_left₀ _ hα.ne', Real.toNNReal_coe]
  have e2 : X.physical (X.α * τ.1 + X.α * p) = τ.2.1 := by
    rw [Diagram.physical, ← mul_add, mul_div_cancel_left₀ _ hα.ne']
    simp [p]
  rw [e1, e2] at h1
  refine bad ⟨cs, q, h1, ?_⟩
  change pace X * p - q ≤ K / X.d * B (X.α * p) * u ^ (2 * a)⁻¹
  have e3 : pace X * p - q =
      (X.α * p * X.speed 0 - (X.d * q - X.drift * (X.α * p))) / X.d := by
    unfold pace
    field_simp
    ring
  rw [e3, div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h2 hd.le

lemma toReal_mul_le {n : ℕ} {x y : ℝ} (hn : (n : ℝ) ≤ y) :
    (n : ℝ≥0∞) * ENNReal.ofReal x ≤ ENNReal.ofReal (y * x) := by
  rw [ENNReal.ofReal_mul ((Nat.cast_nonneg n).trans hn), ← ENNReal.ofReal_natCast]
  gcongr

/-- The sum of the failures over the levels. -/
lemma levels_fail {S : Type v} [MeasurableSpace S] (P : Measure S) {A Cst u : ℝ} {J : ℕ}
    (hA : 0 ≤ A) (hC : 0 ≤ Cst) (hu : 0 ≤ u) (bad : ℕ → Set S)
    (T : ℕ → Finset (Time × Time × ℤ × ℤ))
    (h : ∀ j < J, P (bad j) ≤ (T j).card * ENNReal.ofReal (Cst * exp (-(12 * (u + j)))))
    (hcard : ∀ j < J, ((T j).card : ℝ) ≤ A * 8 ^ (4 * j)) :
    P (⋃ j ∈ Finset.range J, bad j) ≤ ENNReal.ofReal (2 * A * Cst * exp (-u)) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ j ∈ Finset.range J, P (bad j)
      ≤ ∑ j ∈ Finset.range J, ENNReal.ofReal (A * 8 ^ (4 * j) * (Cst * exp (-(12 * (u + j))))) :=
        Finset.sum_le_sum fun j hj => (h j (Finset.mem_range.1 hj)).trans
          (toReal_mul_le (hcard j (Finset.mem_range.1 hj)))
    _ = ENNReal.ofReal (∑ j ∈ Finset.range J, A * 8 ^ (4 * j) * (Cst * exp (-(12 * (u + j))))) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (level_fail hA hC hu J)

/-- The sum of the failures over all grid ages next to the ends. -/
lemma ends_fail {S : Type v} [MeasurableSpace S] (X : Diagram S) {e D t z A h w : ℝ} {M : ℤ}
    (hD : 1 ≤ D) (ht : 0 < t) (hA : A ^ 2 ≤ t) (hh : 1 ≤ h) (hM : 0 < M) (hMh : (M : ℝ) ≤ h / 4)
    (hw : w ≤ h / 16) :
    X.law (⋃ i ∈ timeBoxAt e D t h, {ω | ¬ EndGood X h M (endSites z (D * A ^ 2)) i ω}) ≤
      ENNReal.ofReal (8 * ((D + 5) * (2 * D + 1)) * (1 + t) ^ 2 * exp (-w)) := by
  refine (union_card _ _ _ _ fun i _ => end_fail X hh hM hMh _ i).trans ?_
  have hI : ((timeBoxAt e D t h).card : ℝ) ≤ (D + 5) * (1 + t) := by
    have h1 := timeBoxAt_card (o := e) (D := D) (t := t) (h := h) (by linarith) (by positivity)
    have h2 : D * t / h ≤ D * t := div_le_self (by positivity) hh
    linarith
  have hY : ((endSites z (D * A ^ 2)).card : ℝ) ≤ (2 * D + 1) * (1 + t) := by
    have h1 := endSites_card (z := z) (ρ := D * A ^ 2) (by positivity)
    have h2 : D * A ^ 2 ≤ D * t := by gcongr
    linarith
  refine (toReal_mul_le hI).trans (ENNReal.ofReal_le_ofReal ?_)
  calc (D + 5) * (1 + t) * (8 * (endSites z (D * A ^ 2)).card * exp (-(h / 16)))
      ≤ (D + 5) * (1 + t) * (8 * ((2 * D + 1) * (1 + t)) * exp (-w)) := by gcongr
    _ = _ := by ring

/-- **L:mix-a35.** -/
theorem uniformJoins (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (hdir : UniformDirections.{v}) : UniformJoins.{v} := by
  classical
  obtain ⟨t₀, a, b, R, ht₀, ha, hab, hb, hR1, scale, pairs⟩ := linked_scale hs hr hdir
  set k₀ := (2 * a)⁻¹ with hk₀
  have hk0 : 0 ≤ k₀ := by positivity
  refine ⟨⌈max k₀ 1⌉₊, Nat.one_le_ceil_iff.2 (lt_max_of_lt_right one_pos), fun D hD => ?_⟩
  set D' := (2 * D + 1) * (8 / 3) + 2 with hD'
  obtain ⟨K, Cst, ts, hK, hCst, hts16, htst, pair⟩ := pairs D' (by linarith)
  have hts : 0 < ts := by linarith
  obtain ⟨L, hL0, hL⟩ := level_sum ha hk0
  obtain ⟨H, -, wide⟩ := last_width ht₀ ha hab hb hR1 (by norm_num : (0 : ℝ) ≤ 4)
  obtain ⟨E, hE, low⟩ := low_ratios ht₀ ha hab hb hR1
  set C₂ := max (max (16 * ts) (2 * t₀)) (max 128 H) with hC₂
  have c2a : 16 * ts ≤ C₂ := (le_max_left _ _).trans (le_max_left _ _)
  have c2b : 2 * t₀ ≤ C₂ := (le_max_right _ _).trans (le_max_left _ _)
  have c2c : 128 ≤ C₂ := (le_max_left _ _).trans (le_max_right _ _)
  have c2d : H ≤ C₂ := (le_max_right _ _).trans (le_max_right _ _)
  have hC₂0 : 0 < C₂ := by linarith
  obtain ⟨A₁, hA0, hA⟩ := end_cost hE (v := 42) hC₂0.le
  set A_D := 37 ^ 2 * 68 ^ 2 * 64 * D ^ 4 with hA_D
  set A_c := 37 ^ 2 * 68 ^ 2 * D ^ 4 with hA_c
  set Cw := 8 * ((D + 5) * (2 * D + 1)) with hCw
  set Cprob := 4 * A_D * Cst + A_c * Cst + Cw * (4 * (257 * C₂) ^ 2) with hCprob
  set Ccost := 2 * K * R * 12 ^ k₀ * L + 2 * K + A₁ with hCcost
  set Q := max (max Ccost Cprob) (32 * C₂) with hQ
  have q1 : Ccost ≤ Q := (le_max_left _ _).trans (le_max_left _ _)
  have q2 : Cprob ≤ Q := (le_max_right _ _).trans (le_max_left _ _)
  have q3 : 32 * C₂ ≤ Q := le_max_right _ _
  refine ⟨Q, by linarith, fun S _ X t A u e z hu hQt hAt he => ?_⟩
  obtain ⟨B, hBs⟩ := scale S X
  have hRB := hBs.1
  have hup : u ^ max k₀ 1 ≤ u ^ ⌈max k₀ 1⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu (Nat.le_ceil _)
  have huk : u ≤ u ^ max k₀ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hu (le_max_right k₀ 1)
  have ht32 : C₂ * u ≤ t / 32 := by
    have : 32 * C₂ * u ≤ Q * u ^ ⌈max k₀ 1⌉₊ :=
      mul_le_mul q3 (huk.trans hup) (by linarith) (by linarith)
    linarith
  have ht : 0 < t := by nlinarith
  obtain ⟨J, hfit', hlast'⟩ := last_level (k₂ := 1) hC₂0 zero_le_one hu (by rwa [Real.rpow_one])
  have hfit : ∀ j ≤ J, C₂ * (u + j) ≤ levelLen t j := fun j hj => by
    simpa [Real.rpow_one] using hfit' j hj
  have hlast : levelLen t (J + 1) < C₂ * (u + J + 1) := by
    have := hlast'
    rw [Real.rpow_one] at this
    push_cast at this
    linarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  set h := levelLen t J with hh
  have hJge : C₂ ≤ h := (le_mul_of_one_le_right hC₂0.le (by linarith)).trans (hfit J le_rfl)
  have hJ1 : 1 ≤ h := by linarith
  have hsucc : levelLen t (J + 1) = h / 8 := levelLen_succ t J
  have h8J : h * 8 ^ J * 32 = t := by
    rw [hh]
    unfold levelLen
    field_simp
  have h2J : (2 : ℝ) ^ J < t := by
    have h1 : (2 : ℝ) ^ J ≤ 8 ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
    have h2 : (1 : ℝ) ≤ 8 ^ J := one_le_pow₀ (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right hJ1 (by positivity : (0 : ℝ) ≤ 8 ^ J)
    linarith
  have hhJ8 : h ≤ 8 * C₂ * (u + J + 1) := by linarith
  have htmax : t ≤ 256 * C₂ * 8 ^ J * (u + J + 1) := by
    have := mul_le_mul_of_nonneg_left hhJ8 (by positivity : (0 : ℝ) ≤ 32 * 8 ^ J)
    linarith
  have hht : h ≤ t := by
    rw [hh]
    exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
      (div_le_self ht.le (by norm_num))
  have htt₀ : t₀ ≤ t := by linarith
  have hAB : A = B t := (hBs.2 t htt₀).2.2 A hAt
  subst hAB
  have hB1 := (hBs.2 t₀ le_rfl).1.1
  have hBt : 0 ≤ B t := zero_le_one.trans (hBs.2 t htt₀).1.1
  have hBsq : B t ^ 2 ≤ t := by
    have := pow_le_pow_left₀ hBt (hBs.2 t htt₀).2.1 2
    rwa [Real.sq_sqrt ht.le] at this
  have hD'2 : (2 * D + 1) * (8 / 3) + 2 / B t₀ ^ 2 ≤ D' := by
    have : 2 / B t₀ ^ 2 ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ hB1)
    linarith
  have hα : 0 < (X.α : ℝ) := X.pos
  have hRp := ratios_div hRB hα X.α.2.2
  have eB : B (X.α * (t / X.α)) = B t := by rw [mul_div_cancel₀ _ hα.ne']
  -- the families of links
  let Bp : ℝ → ℝ := fun s => B (X.α * s)
  let TT := fun j => topLinksAt (e / X.α) D (t / X.α) z (D * B t ^ 2) (ts / X.α) D' Bp u j
  let TB := fun j => botLinksAt (e / X.α) D (t / X.α) z (D * B t ^ 2) (ts / X.α) D' Bp u j
  let TC := centralLinksAt (e / X.α) D (t / X.α) z (D * B t ^ 2) (ts / X.α) D' Bp u
  let badL : Finset (Time × Time × ℤ × ℤ) → ℝ → Set S := fun T w =>
    {ω | ∃ τ ∈ T, ¬ linkOK (X.N ω) (marks (X.B ω)) (pace X) (K / X.d) k₀ w Bp τ}
  let Y := endSites z (D * B t ^ 2)
  let I := timeBoxAt e D t h
  let badE : Set S := ⋃ i ∈ I, {ω | ¬ EndGood X h (Ring.Join.mesh B t J) Y i ω}
  let Bad : Set S := {ω | ¬ regular (X.N ω)} ∪ (⋃ j ∈ Finset.range J, badL (TT j) (12 * (u + j))) ∪
    (⋃ j ∈ Finset.range J, badL (TB j) (12 * (u + j))) ∪ badL TC u ∪ badE
  -- off the bad events all pairs are joined
  have hsub : (joinsNear X e t (B t) D (Q * B t * u ^ ⌈max k₀ 1⌉₊) z)ᶜ ⊆ Bad := by
    intro ω hω
    by_contra good
    simp only [Bad, mem_union, not_or, mem_ofPred_eq, not_not] at good
    obtain ⟨⟨⟨⟨g0, gT⟩, gB⟩, gC⟩, gE⟩ := good
    refine hω fun s r x y hes hre h1 h2 hx hy => ?_
    have j := connects_of_good X hRB (e := e) (D := D) (t := t) (z := z) (ts := ts) (D' := D')
      (K := K) (u := u) (C₂ := C₂) (L := L) (J := J) g0 hD hts c2a c2b hu ht hfit hJ1 hD'2 hK
      (fun I => hL t u I ht hu)
      (fun j hj τ hτ => by
        by_contra hc
        exact gT (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, τ, hτ, hc⟩))
      (fun j hj τ hτ => by
        by_contra hc
        exact gB (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, τ, hτ, hc⟩))
      (fun τ hτ => by
        by_contra hc
        exact gC ⟨τ, hτ, hc⟩)
      (fun i hi => by
        by_contra hc
        exact gE (mem_iUnion₂.2 ⟨i, hi, hc⟩)) he hes hre h1 h2 hx hy
    intro w w1 w2
    obtain ⟨q, V, h3, h4⟩ := j w w1 w2
    refine ⟨q, V, h3, h4.trans ?_⟩
    have p1 := hA u t h J hu htt₀ h2J hhJ8
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 42)] at p1
    have p2 : A₁ * E t * u ≤ A₁ * B t * u ^ max k₀ 1 := by
      have := low B hRB hB1 t htt₀
      gcongr
    have p3 : (0 : ℝ) ≤ u ^ max k₀ 1 := by linarith
    calc (2 * K * R * 12 ^ k₀ * L + 2 * K) * B t * u ^ max k₀ 1 + 165 * h
        ≤ Ccost * B t * u ^ max k₀ 1 := by rw [hCcost]; linarith
      _ ≤ Q * B t * u ^ max k₀ 1 := by gcongr
      _ ≤ Q * B t * u ^ ⌈max k₀ 1⌉₊ := by
        have : 0 ≤ Q := by linarith
        gcongr
  -- the bounds
  have bL (T : Finset (Time × Time × ℤ × ℤ)) (w : ℝ) (hw : 1 ≤ w)
      (hT : ∀ τ ∈ T, linkCond (ts / X.α) D' Bp w τ) :
      X.law (badL T w) ≤ T.card * ENNReal.ofReal (Cst * exp (-w)) :=
    link_fail htst hts pair X hBs hw T hT
  have eBp : Bp (t / X.α) = B t := eB
  have cardL : ∀ j < J, ((TT j).card : ℝ) ≤ A_D * 8 ^ (4 * j) ∧
      ((TB j).card : ℝ) ≤ A_D * 8 ^ (4 * j) := fun j hj => by
    have hj1 : t₀ / X.α ≤ levelLen (t / X.α) (j + 1) := by
      rw [levelLen_div]
      have h1 := hfit (j + 1) hj
      have h2 : C₂ ≤ C₂ * (u + (j + 1 : ℕ)) :=
        le_mul_of_one_le_right hC₂0.le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
      exact div_le_div_of_nonneg_right (by linarith) hα.le
    have := level_card_at hRp (o := e / X.α) (z := z) (ts := ts / X.α) (D' := D') (u := u) hD
      (div_pos ht hα) j hj1
    simp only [eB] at this
    exact this
  have b0 : X.law {ω | ¬ regular (X.N ω)} = 0 := ae_iff.1 (regular_ae X.clocks.1)
  have bT := levels_fail X.law (by positivity) hCst (by linarith) (fun j => badL (TT j) _) TT
    (fun j hj => bL (TT j) _ (by linarith [Nat.cast_nonneg (α := ℝ) j])
      fun τ hτ => (Finset.mem_filter.1 hτ).2) (fun j hj => (cardL j hj).1)
  have bB := levels_fail X.law (by positivity) hCst (by linarith) (fun j => badL (TB j) _) TB
    (fun j hj => bL (TB j) _ (by linarith [Nat.cast_nonneg (α := ℝ) j])
      fun τ hτ => (Finset.mem_filter.1 hτ).2) (fun j hj => (cardL j hj).2)
  have bC : X.law (badL TC u) ≤ ENNReal.ofReal (A_c * Cst * exp (-u)) := by
    refine (bL _ u hu fun τ hτ => (Finset.mem_filter.1 hτ).2).trans ?_
    have h0 : t₀ / X.α ≤ levelLen (t / X.α) 0 := by
      rw [levelLen_div]
      have h1 := hfit 0 (Nat.zero_le _)
      have h2 : C₂ ≤ C₂ * (u + ((0 : ℕ) : ℝ)) :=
        le_mul_of_one_le_right hC₂0.le (by simpa using hu)
      exact div_le_div_of_nonneg_right (by linarith) hα.le
    have h3 := central_card_at hRp (o := e / X.α) (z := z) (ts := ts / X.α) (D' := D') (u := u) hD
      (div_pos ht hα) h0
    simp only [eB] at h3
    rw [mul_assoc]
    exact toReal_mul_le h3
  -- the ends
  have hM := mesh_bounds B t J
  have hMh : (Ring.Join.mesh B t J : ℝ) ≤ h / 4 := by
    have h1 := wide B hRB (hBs.2 t₀ le_rfl).2.1 h (c2d.trans hJge)
    have h2 : (Ring.Join.mesh B t J : ℝ) ≤ B h ^ 2 + 1 := hM.2
    linarith
  have bE : X.law badE ≤ ENNReal.ofReal (Cw * (4 * (257 * C₂) ^ 2) * exp (-u)) := by
    have h1 := ends_fail X hD ht hBsq (e := e) (z := z) hJ1 (by omega) hMh
      (w := 1 / 16 * C₂ * (u + J)) (by linarith [hfit J le_rfl])
    have h2 := end_sum (κ := 1 / 16) (by linarith : 1 ≤ C₂) (by linarith) ht.le htmax (by linarith)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, mul_assoc Cw]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hP : X.law Bad ≤ ENNReal.ofReal (Cprob * exp (-u)) := by
    have e1 : Cprob * exp (-u) = 2 * A_D * Cst * exp (-u) + 2 * A_D * Cst * exp (-u) +
        A_c * Cst * exp (-u) + Cw * (4 * (257 * C₂) ^ 2) * exp (-u) := by rw [hCprob]; ring
    rw [e1, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_union_le _ _).trans (add_le_add ?_ bE)
    refine (measure_union_le _ _).trans (add_le_add ?_ bC)
    refine (measure_union_le _ _).trans (add_le_add ?_ bB)
    refine (measure_union_le _ _).trans ?_
    rw [b0, zero_add]
    exact bT
  calc X.law.real _ ≤ Cprob * exp (-u) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans hP)
    _ ≤ Q * exp (-u) := by gcongr

end TetrominoDeposition.Mix.Joins
