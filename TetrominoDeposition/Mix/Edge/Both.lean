/-
Le Chen. The edge, module 3: L:power-edge-travel, E:power-edge-both.
The variation of a chain is read from the reaches of the boxes where its steps end, by
induction along the chain, so no bound on the depth of the search enters. The defect ε
costs a small part of the scale, since ε r ≤ 1.
-/
module

public import TetrominoDeposition.Mix.Edge.Rows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal

namespace TetrominoDeposition.Mix.Edge

open Graphical Cell Chord Cell.Edge

variable {f : Film} {r t : Time} {k : ℕ} {p : ℕ → ℤ}

/-- A sum of weights along the boxes L (j + 1) is one entry of the maximum over lists. -/
lemma chain_rows {H : ℤ → Film → ℝ} {L : ℕ → ℤ} {V : ℕ} {sv : Fin k → ℤ}
    (hsv : sv ∈ signedBall k V) (hL : ∀ i ≤ k, listOf sv i = L (k - i)) :
    ∑ j ∈ range k, H (L (j + 1)) (excerpt (cut t j) t f) ≤ maxSum (rows t H k) k V f := by
  have e : ∑ j ∈ range k, H (L (j + 1)) (excerpt (cut t j) t f) =
      ∑ i ∈ range k, rows t H k i (listOf sv i) f := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    simp only [rows, hL i hi'.le, rev, ite_eq_left hi']
    rw [show k - 1 - i + 1 = k - i by omega]
  rw [e]
  exact Finset.le_sup' (fun s => ∑ i ∈ range k, rows t H k i (listOf s i) f) hsv

/-- One step of a chain is at most the sticky age times one plus the two reach weights. -/
lemma step_le (hf : readyFilm f) (hr : 1 ≤ (r : ℝ)) {j : ℕ}
    (h : passage (frames f) f.val.2 (cut t j) (cut t j + t) (p j) (p (j + 1)) ≠ ⊥) :
    |(p j : ℝ) - p (j + 1)| ≤ r * (1 + (Gz true r t (p (j + 1) / bw r) (excerpt (cut t j) t f) +
      Gz false r t (p (j + 1) / bw r) (excerpt (cut t j) t f))) := by
  set G := excerpt (cut t j) t f
  have hr0 : 0 < (r : ℝ) := by linarith
  have h1 := reach_le hf h
  have h2 := left_le hf h
  push_cast at h1 h2
  have b1 := le_boxSup r (sideTop true t) G (p (j + 1))
  have b2 := le_boxSup r (sideTop false t) G (p (j + 1))
  have w : ∀ b, boxSup r (sideTop b t) (p (j + 1) / bw r) G ≤
      r * (1 + Gz b r t (p (j + 1) / bw r) G) := fun b => by
    have := le_max_left (boxSup r (sideTop b t) (p (j + 1) / bw r) G - r) 0
    unfold Gz
    field_simp
    linarith
  have n1 := mul_nonneg hr0.le (Gz_nonneg true r t (p (j + 1) / bw r) G)
  have n2 := mul_nonneg hr0.le (Gz_nonneg false r t (p (j + 1) / bw r) G)
  have w1 := w true
  have w2 := w false
  have s1 : sideTop true t G (p (j + 1)) = reachTop t G (p (j + 1)) := rfl
  have s2 : sideTop false t G (p (j + 1)) = leftTop t G (p (j + 1)) := rfl
  rw [abs_le]
  constructor <;> linarith

/-- The variation of a chain with small reaches along every list is of order k r. -/
theorem variation_le (hf : readyFilm f) (hr : 1 ≤ (r : ℝ)) (hpk : p k = 0)
    (hwin : ∀ j < k, passage (frames f) f.val.2 (cut t j) (cut t j + t) (p j) (p (j + 1)) ≠ ⊥)
    (hz : ∀ b, maxSum (rows t (Gz b r t) k) k (21 * k) f ≤ k) :
    ∑ j ∈ range k, |(p j : ℝ) - p (j + 1)| ≤ 10 * k * r := by
  have hr0 : 0 < (r : ℝ) := by linarith
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have key : ∀ m ≤ k, ∑ j ∈ range k,
      |(p (max j (k - m)) : ℝ) - p (max (j + 1) (k - m))| ≤ 3 * k * r := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Finset.sum_eq_zero fun j hj => ?_]
      · positivity
      · have := mem_range.mp hj
        rw [max_eq_right (by omega), max_eq_right (by omega), sub_self, abs_zero]
    | succ m ih =>
      intro hm
      have h10 : ∑ j ∈ range k, |((fun j => p (max j (k - m))) j : ℝ) -
          (fun j => p (max j (k - m))) (j + 1)| ≤ 10 * k * r :=
        (ih (by omega)).trans (by nlinarith)
      obtain ⟨sv, hsv, hl⟩ := box_list (p := fun j => p (max j (k - m))) hr
        (by show p (max k (k - m)) = 0; rw [max_eq_left (by omega), hpk]) h10
      have hrow : ∀ b, ∑ j ∈ range k, Gz b r t (p (max (j + 1) (k - m)) / bw r)
          (excerpt (cut t j) t f) ≤ k := fun b =>
        (chain_rows (L := fun j => p (max j (k - m)) / (bw r : ℤ)) hsv hl).trans (hz b)
      calc ∑ j ∈ range k, |(p (max j (k - (m + 1))) : ℝ) - p (max (j + 1) (k - (m + 1)))|
          ≤ ∑ j ∈ range k, r * (1 + (Gz true r t (p (max (j + 1) (k - m)) / bw r)
              (excerpt (cut t j) t f) + Gz false r t (p (max (j + 1) (k - m)) / bw r)
              (excerpt (cut t j) t f))) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' := mem_range.mp hj
            rcases lt_or_ge j (k - (m + 1)) with h | h
            · rw [max_eq_right (by omega), max_eq_right (by omega), sub_self, abs_zero]
              have h1 := Gz_nonneg true r t (p (max (j + 1) (k - m)) / bw r)
                (excerpt (cut t j) t f)
              have h2 := Gz_nonneg false r t (p (max (j + 1) (k - m)) / bw r)
                (excerpt (cut t j) t f)
              positivity
            · rw [max_eq_left h, max_eq_left (by omega), max_eq_left (by omega)]
              exact step_le hf hr (hwin j hj')
        _ = r * (k + (∑ j ∈ range k, Gz true r t (p (max (j + 1) (k - m)) / bw r)
              (excerpt (cut t j) t f) + ∑ j ∈ range k,
              Gz false r t (p (max (j + 1) (k - m)) / bw r) (excerpt (cut t j) t f))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
            simp
        _ ≤ r * (k + (k + k)) := by gcongr <;> exact hrow _
        _ = 3 * k * r := by ring
  have h := key k le_rfl
  simp only [Nat.sub_self, max_eq_left (Nat.zero_le _)] at h
  exact h.trans (by nlinarith)

/-- E:power-edge-both on one realization, with the variation in units of the sticky age. -/
def BothEvent (n : Counts) (c : Marks) (t : Time) (v M a L ε C₀ : ℝ) (k : ℕ) : Prop :=
  ∃ p q : ℕ → ℤ, p k = 0 ∧
    (∀ j < k, passage n c (cut t j) (cut t (j + 1)) (p j) (p (j + 1)) = ↑(q j)) ∧
    ∑ j ∈ range k, |(p j : ℝ) - p (j + 1)| ≤ 10 * k * (a * t) ∧
    ∑ j ∈ range k, max (bs t v M q j) 0 ≤ C₀ * k ∧
    L * ∑ j ∈ range k, max (zs a t p j) 0 ≤ ε * k ∧
    -(2 * ε * k) ≤ ∑ j ∈ range k, bs t v M q j ∧
    ∑ j ∈ range k, max (-bs t v M q j) 0 ≤ (C₀ + 2) * k ∧
    ∑ j ∈ range k, |zs a t p j| ≤ (C₀ + 3) * k / L

/-- The event of the library, where the variation is in units of the physical time. -/
lemma BothEvent.weaken {n : Counts} {c : Marks} {v M a L ε C₀ : ℝ} (ha : a ≤ 1)
    (h : BothEvent n c t v M a L ε C₀ k) : bothEvent n c t v M a L ε C₀ k := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h
  refine ⟨p, q, h1, h2, h3.trans ?_, h4⟩
  have : a * t ≤ t := mul_le_of_le_one_left t.2 ha
  gcongr

/-- The pathwise part of E:power-edge-both. -/
theorem path_both (hf : readyFilm f) {v M a L ε C₀ : ℝ} (hr : 1 ≤ (r : ℝ)) (har : (r : ℝ) = a * t)
    (hM : 0 < M) (hL : 1 ≤ L) (hε : ε ≤ 1)
    (hlong : (cut t k : ℝ) * (v + a * (L * M / (a * t))) - ε * M * k ≤
      lineScore (frames f) (marks (flags f)) 0 (initialWindow (cut t k)) .output
        (L * M / (a * t)))
    (hb : maxSum (rows t (Gb r t v M) k) k (21 * k) f ≤ C₀ * k)
    (hz : ∀ b, L * maxSum (rows t (Gz b r t) k) k (21 * k) f ≤ ε * k) :
    BothEvent (frames f) (marks (flags f)) t v M a L ε C₀ k := by
  have hL0 : 0 < L := by linarith
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hat : 0 < a * t := by rw [← har]; linarith
  have hz1 : ∀ b, maxSum (rows t (Gz b r t) k) k (21 * k) f ≤ k := fun b => by
    have h0 : 0 ≤ maxSum (rows t (Gz b r t) k) k (21 * k) f := by
      refine le_trans ?_ (Finset.le_sup' _ (zero_mem_signedBall k (21 * k)))
      exact Finset.sum_nonneg fun i _ => Gz_nonneg b r t _ _
    nlinarith [hz b]
  obtain ⟨p, Q, hpk, hch, hQ⟩ := best_chain (b := marks (flags f)) hf.1 hf.2 t k
    (L * M / (a * t))
  obtain ⟨q, hq, hqs⟩ := chain_split k Q hch
  have hwin : ∀ j < k, passage (frames f) f.val.2 (cut t j) (cut t j + t) (p j) (p (j + 1)) =
      ↑(q j) := fun j hj => by rw [flags_marks f, ← cut_succ']; exact hq j hj
  have hne : ∀ j < k, passage (frames f) f.val.2 (cut t j) (cut t j + t) (p j) (p (j + 1)) ≠ ⊥ :=
    fun j hj => by rw [hwin j hj]; exact WithBot.coe_ne_bot
  have hvar := variation_le hf hr hpk hne hz1
  obtain ⟨sv, hsv, hl⟩ := box_list hr hpk hvar
  have hbsum : ∑ j ∈ range k, max (bs t v M q j) 0 ≤ C₀ * k := by
    refine le_trans (Finset.sum_le_sum fun j hj => ?_)
      ((chain_rows (H := Gb r t v M) (L := fun j => p j / (bw r : ℤ)) hsv hl).trans hb)
    have hr' := reward_le_pathTop hf (hwin j (mem_range.mp hj))
    have hb' := le_boxSup r (pathTop t) (excerpt (cut t j) t f) (p (j + 1))
    unfold bs Gb
    refine max_le (div_le_div_of_nonneg_right ?_ hM.le) (by positivity)
    exact le_trans (by linarith) (le_max_left _ _)
  have hzsum : L * ∑ j ∈ range k, max (zs a t p j) 0 ≤ ε * k := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun j hj => ?_)
      (chain_rows (H := Gz true r t) (L := fun j => p j / (bw r : ℤ)) hsv hl)) hL0.le) (hz true)
    have hr' := reach_le hf (hne j (mem_range.mp hj))
    have hb' := le_boxSup r (reachTop t) (excerpt (cut t j) t f) (p (j + 1))
    push_cast at hr'
    unfold zs Gz
    rw [har]
    refine max_le (div_le_div_of_nonneg_right ?_ hat.le) (by positivity)
    refine le_trans ?_ (le_max_left _ _)
    show (p j : ℝ) - p (j + 1) - a * t ≤ boxSup r (reachTop t) _ _ - a * t
    linarith
  set u := L * M / (a * t)
  have hcut : (cut t k : ℝ) = k * t := by simp [cut]
  have hqR : ∑ j ∈ range k, (q j : ℝ) = Q := by exact_mod_cast hqs
  have hbeq : ∑ j ∈ range k, bs t v M q j = ((Q : ℝ) - k * t * v) / M := by
    simp only [bs]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hqR, Finset.sum_const, card_range,
      nsmul_eq_mul]
    ring
  have ha0 : a ≠ 0 := fun h => by simp [h] at hat
  have ht0 : (t : ℝ) ≠ 0 := fun h => by simp [h] at hat
  have hzeq : L * ∑ j ∈ range k, zs a t p j = u * p 0 / M - L * k := by
    simp only [zs]
    rw [← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun j => (p j : ℝ)) k, Finset.sum_const, card_range, nsmul_eq_mul,
      hpk]
    simp only [u]
    field_simp
    ring
  have hu : a * t * u = L * M := by simp only [u]; field_simp
  have hlong' : -(ε * k) ≤ ∑ j ∈ range k, (bs t v M q j + L * zs a t p j) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbeq, hzeq]
    have h2 : (k:ℝ) * t * v + k * (L * M) - ε * M * k ≤ Q + u * p 0 := by
      calc (k:ℝ) * t * v + k * (L * M) - ε * M * k
          = (cut t k : ℝ) * (v + a * u) - ε * M * k := by rw [hcut, ← hu]; ring
        _ ≤ _ := hlong
        _ = Q + u * p 0 := hQ.symm
    have h3 : (k:ℝ) * L - ε * k ≤ ((Q : ℝ) - k * t * v + u * p 0) / M := by
      rw [le_div_iff₀ hM]; linarith
    have e : ((Q : ℝ) - k * t * v) / M + (u * p 0 / M - L * k) =
        ((Q : ℝ) - k * t * v + u * p 0) / M - L * k := by ring
    rw [e]; linarith
  obtain ⟨pb1, pb2, pb3⟩ := path_bounds hL0 hε hlong' hbsum hzsum
  exact ⟨p, q, hpk, hq, by rw [← har]; exact hvar, hbsum, hzsum, pb1, pb2, pb3⟩

/-! ### The probability of the event -/

/-- The loss at the slope L M / r from the defect: small against the scale for large ages. -/
lemma defect_small {α : unitInterval} {P : Measure Film} {ε K T : ℝ} (E : Triple α P ε K T)
    {L δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ) (h1 : 1 ≤ (α : ℝ) * t)
    (hrL : L / δ ≤ ((α : ℝ) * t) ^ ae) (hT : (α : ℝ) * t ≤ T) :
    t * (ε * √(α : ℝ) * max 1 (√(α : ℝ) * (L * Mu α K t / (α * t)))) ≤ δ * Mu α K t := by
  have hs := E.root_pos
  have hq := E.root_sq
  have hK := E.one_le
  have hd := E.defect_le hT
  have hε := E.defect
  set s := √(α : ℝ)
  set r := (α : ℝ) * t with hr
  have hr0 : 0 < r := by linarith
  have hx : 1 ≤ r ^ ae := Real.one_le_rpow h1 (by norm_num [Cell.Edge.ae])
  have hle : r ^ ae ≤ r := by
    conv_rhs => rw [← Real.rpow_one r]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [Cell.Edge.ae])
  have hLx : L ≤ δ * r ^ ae := by rw [div_le_iff₀ hδ] at hrL; linarith
  have hM : Mu α K t = K * r ^ ae / s := rfl
  have e1 : (t : ℝ) * (ε * s) = ε * r / s := by
    rw [hr, eq_div_iff hs.ne']
    linear_combination (t : ℝ) * ε * hq
  have hA : (t : ℝ) * (ε * s) * 1 ≤ δ * Mu α K t := by
    rw [mul_one, e1, hM, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hs.le
    nlinarith [mul_nonneg hδ.le (by linarith : 0 ≤ r ^ ae)]
  have hB : (t : ℝ) * (ε * s) * (s * (L * Mu α K t / r)) ≤ δ * Mu α K t := by
    have hMp : 0 < Mu α K t := E.scale_pos hr0
    have e2 : (t : ℝ) * (ε * s) * (s * (L * Mu α K t / r)) = ε * L * Mu α K t := by
      rw [e1]; field_simp
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ hMp.le
    have : ε * L ≤ ε * (δ * r ^ ae) := mul_le_mul_of_nonneg_left hLx hε
    nlinarith [mul_le_mul_of_nonneg_left hle (mul_nonneg hε hδ.le)]
  rcases max_cases (1 : ℝ) (s * (L * Mu α K t / r)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · linarith
  · linarith

/-- Large ages have large powers. -/
lemma exists_age (B : ℝ) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r → B ≤ r ^ ae := by
  have h := (tendsto_rpow_atTop (show (0:ℝ) < ae by norm_num [Cell.Edge.ae])).eventually_ge_atTop B
  obtain ⟨r₀, h₀⟩ := eventually_atTop.mp h
  exact ⟨max 1 r₀, le_max_left _ _, fun r hr => h₀ r ((le_max_right _ _).trans hr)⟩

/-- E:power-edge-both. The first age depends on L and ε' alone. -/
theorem near_both {L δ : ℝ} (hL : 1 ≤ L) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (α : unitInterval) (P : Measure Film) [IsProbabilityMeasure P]
      (ε K T : ℝ), Triple α P ε K T → ∀ t : Time, r₀ ≤ (α : ℝ) * t → (α : ℝ) * t ≤ T →
      ∀ᶠ k : ℕ in atTop, (3 / 4 : ℝ) ≤ P.real {f | BothEvent (frames f) (marks (flags f)) t
        (v0 P) (Mu α K t) α L δ edgeC0 k} := by
  set lc := 1 + 12 * listConst 21 with hlc
  have hlc0 : 1 ≤ lc := by have := listConst_nonneg 21; linarith
  have hL0 : 0 < L := by linarith
  set κ := δ / (24 * L * lc)
  have hκ : 0 < κ := by positivity
  obtain ⟨r₁, hr₁⟩ := bz_small one_pos hκ
  obtain ⟨r₂, hr₂1, hr₂⟩ := exists_age (L / (δ / 2))
  refine ⟨max r₂ r₁, hr₂1.trans (le_max_left _ _), fun α P _ ε K T E t ht hT => ?_⟩
  rw [show edgeC0 = 16 * lc from rfl]
  have hc := E.clocks
  have h1 : 1 ≤ (α : ℝ) * t := hr₂1.trans ((le_max_left _ _).trans ht)
  have ht0 : (0:ℝ) < t := by linarith [Triple.time_ge h1]
  have htpos : (0 : Time) < t := by exact_mod_cast ht0
  have hrpos : 0 < ((age α t : Time) : ℝ) := by rw [age_coe]; linarith
  have hbz : bz 1 (age α t) ≤ κ := hr₁ _ (by rw [age_coe]; exact (le_max_right _ _).trans ht)
  set M := Mu α K t
  have hM : 0 < M := E.scale_pos (by linarith)
  set u := L * M / ((α:ℝ) * t)
  have hu0 : 0 ≤ u := by positivity
  have hloss := defect_small E hL (half_pos hδ0) h1 (hr₂ _ ((le_max_left _ _).trans ht)) hT
  have hvel : v0 P + α * u - δ / 2 * M / t ≤ velocity P frames (marks ∘ flags) u := by
    refine le_trans ?_ (E.near u hu0)
    have : ε * √(α : ℝ) * max 1 (√(α : ℝ) * u) ≤ δ / 2 * M / t := by
      rw [le_div_iff₀ ht0]; linarith
    linarith
  have hlong := long_path hc E.pos u htpos (c₁ := δ * M / 4) (by positivity)
  filter_upwards [hlong.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 32 by norm_num)),
    eventually_ge_atTop 1] with k hk1 hk
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hE3 : P.real {f | 16 * lc * k < maxSum (rows t (Gb (age α t) t (v0 P) M) k) k
      (21 * k) f} ≤ 1 / 16 := by
    refine (maxSum_markov (rows_indep hc t (Gb_meas _ t _ M) k)
      (rows_meas t (Gb_meas _ t _ M) k)
      (fun i j f => Gb_nonneg _ t _ hM.le _ _) (q := 40) (by norm_num) one_pos
      (fun x hx i j => Gb_tail E h1 hT k i j hx) (c := 21) le_rfl
      (by positivity)).trans (le_of_eq ?_)
    rw [div_eq_iff (by positivity)]; ring
  have hE4 : ∀ b, P.real {f | δ * k / L < maxSum (rows t (Gz b (age α t) t) k) k
      (21 * k) f} ≤ 1 / 24 := fun b => by
    refine (maxSum_markov (rows_indep hc t (Gz_meas b _ t) k) (rows_meas t (Gz_meas b _ t) k)
      (fun i j f => Gz_nonneg b _ t _ _) (q := 40) (by norm_num) (bz_pos one_pos hrpos)
      (fun x hx i j => Gz_tail hc b h1 k i j hx) (c := 21) le_rfl
      (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc lc * bz 1 (age α t) * k ≤ lc * κ * k := by gcongr
      _ = 1 / 24 * (δ * k / L) := by simp only [κ]; field_simp
  set A := {f | BothEvent (frames f) (marks (flags f)) t (v0 P) M α L δ (16 * lc) k}
  set E1 := {f | scoreFromZero frames (marks ∘ flags) .output u 0 (cut t k) f <
        (cut t k : ℝ) * velocity P frames (marks ∘ flags) u - 2 * (δ * M / 4) * k}
  set E3 := {f | 16 * lc * k < maxSum (rows t (Gb (age α t) t (v0 P) M) k) k (21 * k) f}
  set E4 : Bool → Set Film := fun b =>
    {f | δ * k / L < maxSum (rows t (Gz b (age α t) t) k) k (21 * k) f}
  set E5 := {f : Film | ¬ readyFilm f}
  have hE5 : P.real E5 = 0 := by
    rw [measureReal_def, ae_iff.mp (film_ready hc), ENNReal.toReal_zero]
  have hsub : Aᶜ ⊆ E1 ∪ E3 ∪ E4 true ∪ E4 false ∪ E5 := by
    intro f hω
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨hn1, hn3⟩, hnt⟩, hnf⟩, hn5⟩ := hn
    have hf : readyFilm f := not_not.mp hn5
    have hcut : (cut t k : ℝ) = k * t := by simp [cut]
    refine hω (path_both hf (by rw [age_coe]; exact h1) (age_coe α t) hM hL hδ1 ?_
      (not_lt.mp hn3) fun b => ?_)
    · have hn1' : (cut t k : ℝ) * velocity P frames (marks ∘ flags) u - 2 * (δ * M / 4) * k ≤
          scoreFromZero frames (marks ∘ flags) .output u 0 (cut t k) f :=
        le_of_not_gt fun h => hn1 h
      refine le_trans ?_ hn1'
      have h2 := mul_le_mul_of_nonneg_left hvel (cut t k).2
      have e : (cut t k : ℝ) * (δ / 2 * M / t) = k * (δ / 2 * M) := by
        rw [hcut]; field_simp
      have h3 : (cut t k : ℝ) * (v0 P + α * u - δ / 2 * M / t) =
          (cut t k : ℝ) * (v0 P + α * u) - k * (δ / 2 * M) := by rw [mul_sub, e]
      change (cut t k : ℝ) * _ ≤ (cut t k : ℝ) * _ at h2
      rw [h3] at h2
      change (cut t k : ℝ) * (v0 P + α * u) - δ * M * k ≤ _
      linarith
    · have : maxSum (rows t (Gz b (age α t) t) k) k (21 * k) f ≤ δ * k / L := by
        cases b
        · exact not_lt.mp hnf
        · exact not_lt.mp hnt
      rw [le_div_iff₀ hL0] at this
      linarith
  have hsplit : 1 ≤ P.real A + P.real Aᶜ := by
    have := measureReal_union_le (μ := P) A Aᶜ
    rwa [Set.union_compl_self, probReal_univ] at this
  have hc' := measureReal_mono (μ := P) hsub (measure_ne_top _ _)
  have u1 := measureReal_union_le (μ := P) (E1 ∪ E3 ∪ E4 true ∪ E4 false) E5
  have u2 := measureReal_union_le (μ := P) (E1 ∪ E3 ∪ E4 true) (E4 false)
  have u3 := measureReal_union_le (μ := P) (E1 ∪ E3) (E4 true)
  have u4 := measureReal_union_le (μ := P) E1 E3
  have g1 := hE4 true
  have g2 := hE4 false
  linarith

end TetrominoDeposition.Mix.Edge
