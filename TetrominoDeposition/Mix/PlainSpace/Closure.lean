/-
Le Chen. The plain spatial bound from the secants of the common speed.
Book, Chapter 19, L:mix-cover, closing bound.
-/
module

public import TetrominoDeposition.Mix.PlainSpace.Chain
public import TetrominoDeposition.Mix.PlainSpace.Numbers
public import TetrominoDeposition.Mix.CoverMotionTarget
public import TetrominoDeposition.Mix.KSecantsAllTarget
public import TetrominoDeposition.Cell.CoverNumbers
public import TetrominoDeposition.Speed.StrictClauses

@[expose] public section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.PlainSpace

open Graphical Cell Cell.SpatialTest
open Ages (Diagram)

universe v

/-- The gap of level `j` against its scale: the exponent grows like `4^j`. -/
lemma level_exponent {P c b Y : ℝ} (hb : 0 < b) (j : ℕ) :
    Y * ((4 : ℝ) ^ (P + 1)) ^ j * (c * b ^ P * (2 : ℝ) ^ (-(P * j))) ^ 2 =
      c ^ 2 * (b ^ (2 * P) * Y * 4 ^ j) := by
  have h2 : 0 < (2 : ℝ) ^ (P * j) := Real.rpow_pos_of_pos (by norm_num) _
  have e₁ : ((4 : ℝ) ^ P) ^ j = (2 : ℝ) ^ (P * j) * (2 : ℝ) ^ (P * j) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), mul_pow,
      ← Real.rpow_mul_natCast (by norm_num)]
  have e₂ : (4 : ℝ) ^ (P + 1) = 4 ^ P * 4 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have e₃ : b ^ (2 * P) = b ^ P * b ^ P := by
    rw [← Real.rpow_add hb]; congr 1; ring
  rw [e₂, mul_pow, e₁, e₃, Real.rpow_neg (by norm_num)]
  field_simp

/-- **`L:mix-cover`, closing bound**, from the secants of the common speed. -/
theorem spatialPlain_of (hK : KSecantsAll.{v}) : UniformSpatialPlain.{v} := by
  obtain ⟨P,c₀,hP,hc₀,secants⟩ := hK
  obtain ⟨A,c,hA,hc,-,level⟩ := level_tail.{v}
  let k := 1 / (4 * (1 + stickyGain 1) ^ 2)
  have hg : 0 < 1 + stickyGain 1 := by
    have : 0 < stickyGain 1 := by unfold stickyGain; positivity
    linarith
  have hk : 0 < k := by positivity
  let c₂ := min 1 c₀
  have hc₂ : 0 < c₂ := lt_min one_pos hc₀
  let D := (4 : ℝ) ^ (P + 1)
  have hD0 : 0 < D := Real.rpow_pos_of_pos (by norm_num) _
  have hD1 : 1 < D := Real.one_lt_rpow (by norm_num) (by linarith)
  let l := min (c * c₂ ^ 2 / D) (k / 16)
  have hl : 0 < l := lt_min (by positivity) (by positivity)
  have l1 : l ≤ c * c₂ ^ 2 / D := min_le_left _ _
  have l2 : l ≤ k / 16 := min_le_right _ _
  obtain ⟨C,hC,sum⟩ := scale_sum hP hA hl
  refine ⟨C,l / 2,4 * P,hC,by positivity,by linarith,?_⟩
  intro α _ b hb hb1 t i m hm x hx S _ X _
  obtain ⟨u,β,hu⟩ := secants S X b ⟨hb,hb1⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨Y,hYd⟩ : ∃ Y : ℝ, Y = m + x := ⟨_,rfl⟩
  have hY : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hmY : (m : ℝ) ≤ Y := by linarith
  rw [← hYd]
  set F := {ω | ∃ j : ℤ, |j - i| ≤ m ∧
    b * (m : ℝ) + x < |X.score 0 (t : ℝ) 0 j ω - X.score 0 (t : ℝ) 0 i ω|} with hF
  rcases eq_or_ne t 0 with rfl | ht
  · -- age zero: no height at all
    have h0 : X.law.real F ≤ X.law.real (∅ : Set S) := by
      refine real_event_le ?_
      filter_upwards [search_ae X] with ω hω hin
      obtain ⟨j,_,hj⟩ := hin
      rw [NNReal.coe_zero, Diagram.score_instant hω.1 hω.2, Diagram.score_instant hω.1 hω.2,
        sub_self, abs_zero] at hj
      nlinarith
    rw [measureReal_empty] at h0
    exact h0.trans (by positivity)
  have ht0 : (0 : ℝ) < t := lt_of_le_of_ne t.2 fun h => ht (NNReal.coe_injective h.symm)
  -- the scales and the ages
  obtain ⟨s,hs⟩ : ∃ s : ℕ → ℝ, s = fun j => Y * D ^ j := ⟨_,rfl⟩
  have hsj : ∀ j, s j = Y * D ^ j := fun j => by rw [hs]
  have hs1 : ∀ j, 1 ≤ s j := fun j => by
    rw [hsj]; exact one_le_mul_of_one_le_of_one_le hY (one_le_pow₀ hD1.le)
  have hss : ∀ j, s (j + 1) = D * s j := fun j => by rw [hsj, hsj, pow_succ]; ring
  have hsm : ∀ j, s j ≤ s (j + 1) := fun j => by
    rw [hss]; exact le_mul_of_one_le_left (by linarith [hs1 j]) hD1.le
  obtain ⟨a,ha⟩ : ∃ a : ℕ → ℝ, a = fun j => min (t : ℝ) (s j) := ⟨_,rfl⟩
  have haj : ∀ j, a j = min (t : ℝ) (s j) := fun j => by rw [ha]
  obtain ⟨J,hJ⟩ : ∃ J, a J = t := by
    obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (t : ℝ) hD1
    refine ⟨J,?_⟩
    rw [haj, hsj]
    exact min_eq_left (hJ.le.trans (le_mul_of_one_le_left (by positivity) hY))
  have a0 : 0 < a 0 := by rw [haj]; exact lt_min ht0 (by linarith [hs1 0])
  have a0t : a 0 ≤ t := by rw [haj]; exact min_le_left _ _
  have a0Y : a 0 ≤ Y := by
    rw [haj, hsj, pow_zero, mul_one]; exact min_le_right _ _
  have band : ∀ j, 0 < u j ∧ u j ≤ 1 / 2 := fun j => by
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hu j
    exact ⟨by linarith,by linarith⟩
  -- one level, for either sign
  have hbP : 0 < b ^ P := Real.rpow_pos_of_pos hb _
  have hbP1 : b ^ P ≤ 1 := Real.rpow_le_one hb.le hb1 (by linarith)
  obtain ⟨Δ,hΔ⟩ : ∃ Δ : ℕ → ℝ, Δ = fun j : ℕ => c₂ * b ^ P * (2 : ℝ) ^ (-(P * j)) := ⟨_,rfl⟩
  have hΔj : ∀ j, Δ j = c₂ * b ^ P * (2 : ℝ) ^ (-(P * j)) := fun j => by rw [hΔ]
  have two : ∀ j : ℕ, 0 < (2 : ℝ) ^ (-(P * j)) ∧ (2 : ℝ) ^ (-(P * j)) ≤ 1 := fun j =>
    ⟨Real.rpow_pos_of_pos (by norm_num) _,Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by have : (0 : ℝ) ≤ P * j := by positivity
          linarith)⟩
  have hΔ0 : ∀ j, 0 < Δ j := fun j => by
    rw [hΔj]; exact mul_pos (mul_pos hc₂ hbP) (two j).1
  have hΔ1 : ∀ j, Δ j ≤ 1 := fun j => by
    rw [hΔj]
    have h₁ : c₂ * b ^ P ≤ 1 :=
      (mul_le_of_le_one_right hc₂.le hbP1).trans (min_le_left _ _)
    exact (mul_le_of_le_one_right (by positivity) (two j).2).trans h₁
  have step : ∀ (j : ℕ) (y : ℤ) (w q z : ℝ), -(1 / 2) ≤ w → w < q → q < z → z ≤ 1 / 2 →
      Δ j ≤ min (q - w) (z - q) * (secant X.speed q z - secant X.speed w q) →
      ∀ l₁ l₂ : ℝ, l₁ = a j ∨ l₁ = a (j + 1) → l₂ = a j ∨ l₂ = a (j + 1) →
        X.law.real {ω | rise X t l₂ z y ω < rise X t l₁ w y ω} ≤
          400 * (2 + s j) ^ A * Real.exp (-(l * (b ^ (2 * P) * Y * 4 ^ j))) := by
    intro j y w q z hw h₁ h₂ hz hgap l₁ l₂ hl₁ hl₂
    have hsj0 : 0 < 2 + s j := by linarith [hs1 j]
    rcases le_or_gt (t : ℝ) (s j) with h | h
    · -- both ages are the whole age
      have e₁ : a j = t := by rw [haj]; exact min_eq_left h
      have e₂ : a (j + 1) = t := by rw [haj]; exact min_eq_left (h.trans (hsm j))
      rw [e₁, e₂, or_self] at hl₁ hl₂
      have h0 : X.law.real {ω | rise X t l₂ z y ω < rise X t l₁ w y ω} ≤
          X.law.real (∅ : Set S) := by
        refine real_event_le ?_
        filter_upwards [search_ae X] with ω hω hlt
        rw [hl₁, hl₂] at hlt
        exact absurd hlt (not_lt.2 (rise_mono hω.1 t t (h₁.trans h₂).le y))
      rw [measureReal_empty] at h0
      exact h0.trans (by positivity)
    · have e₁ : a j = s j := by rw [haj]; exact min_eq_right h.le
      have f₁ : s j ≤ a (j + 1) := by rw [haj]; exact le_min h.le (hsm j)
      have f₂ : a (j + 1) ≤ D * s j := by rw [haj, ← hss]; exact min_le_right _ _
      have f₃ : a (j + 1) ≤ t := by rw [haj]; exact min_le_left _ _
      rw [e₁] at hl₁ hl₂
      refine (level S X t (s j) (a (j + 1)) D (hs1 j) f₁ f₃ f₂ y w q z hw h₁ h₂ hz (Δ j) (hΔ0 j)
        (hΔ1 j) hgap l₁ l₂ hl₁ hl₂).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
      have hv : 0 ≤ b ^ (2 * P) * Y * 4 ^ j := by positivity
      calc l * (b ^ (2 * P) * Y * 4 ^ j) ≤ c * c₂ ^ 2 / D * (b ^ (2 * P) * Y * 4 ^ j) :=
            mul_le_mul_of_nonneg_right l1 hv
        _ = c * (c₂ ^ 2 * (b ^ (2 * P) * Y * 4 ^ j) / D) := by ring
        _ = c * (s j * Δ j ^ 2 / D) := by rw [hsj, hΔj, level_exponent hb j]
  have gap : ∀ j, Δ j ≤ min (β j - u (j + 1)) (u j - β j) *
      (secant X.speed (β j) (u j) - secant X.speed (u (j + 1)) (β j)) := by
    intro j
    obtain ⟨-,-,-,-,h⟩ := hu j
    simp only [sub_sub_sub_cancel_right] at h
    refine le_trans ?_ h
    rw [hΔj]
    have := (two j).1
    gcongr
    exact min_le_right _ _
  have gap' : ∀ j, Δ j ≤ min (-β j - -u j) (-u (j + 1) - -β j) *
      (secant X.speed (-β j) (-u (j + 1)) - secant X.speed (-u j) (-β j)) := by
    intro j
    have e₁ : -β j - -u j = u j - β j := by ring
    have e₂ : -u (j + 1) - -β j = β j - u (j + 1) := by ring
    rw [secant_neg (Speed.speed_even X), secant_neg (Speed.speed_even X), e₁, e₂, min_comm,
      neg_sub_neg]
    exact gap j
  -- the failures
  let U : ℕ → ℤ → Set S := fun j y =>
    {ω | rise X t (a j) (u j) y ω < rise X t (a (j + 1)) (u (j + 1)) y ω}
  let L : ℕ → ℤ → Set S := fun j y =>
    {ω | rise X t (a (j + 1)) (-u (j + 1)) y ω < rise X t (a j) (-u j) y ω}
  let bonds := Finset.Ico (i - m) (i + m)
  let sites := Finset.Icc (i - m) (i + m)
  let ends : ℝ × ℤ → Set S := fun p =>
    {ω | b * Y / 4 < |X.score (t - a 0) (a 0) p.1 p.2 ω - X.mean (a 0) p.1|}
  let lev : ℕ → Set S := fun j => ⋃ y ∈ bonds, U j y ∪ L j y
  have cover : ∀ᵐ ω ∂X.law, ω ∈ F →
      ω ∈ (⋃ p ∈ ({u 0, -u 0} : Finset ℝ) ×ˢ sites, ends p) ∪ ⋃ j ∈ Finset.range J, lev j := by
    filter_upwards [search_ae X] with ω hω hin
    by_contra hb'
    simp only [lev, mem_union, mem_iUnion, not_or, not_exists, exists_prop, not_and] at hb'
    obtain ⟨b₁,b₂⟩ := hb'
    obtain ⟨j,hj,hbig⟩ := hin
    have str : ∀ σ ∈ ({u 0, -u 0} : Finset ℝ), ∀ y ∈ sites,
        |X.score (t - a 0) (a 0) σ y ω - X.mean (a 0) σ| ≤ b * Y / 4 := fun σ hσ y hy =>
      not_lt.1 (b₁ (σ,y) (Finset.mem_product.2 ⟨hσ,hy⟩))
    have h := flat_chain hω.1 (fun j => (band j).1.le) hJ (i := i) (m := m)
      (fun j hj y hy => not_lt.1 (b₂ j (Finset.mem_range.2 hj) y hy).1)
      (fun j hj y hy => not_lt.1 (b₂ j (Finset.mem_range.2 hj) y hy).2)
      (str (u 0) (by simp)) (str (-u 0) (by simp)) hj
    have hu0 := (hu 0).2.2.2.1
    have h₁ : u 0 * m ≤ b / 2 * m := by gcongr
    have h₂ : b * x ≤ x := mul_le_of_le_one_left hx hb1
    rw [hYd] at h
    linarith
  -- the straight scores at the first age
  have hr : 0 ≤ b * Y / 4 := by positivity
  have b2 : b ^ (2 * P) ≤ b ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)
  have hend : ∀ p ∈ ({u 0, -u 0} : Finset ℝ) ×ˢ sites, X.law.real (ends p) ≤
      2 * Real.exp (-(l * (b ^ (2 * P) * Y))) := by
    intro p hp
    have hσ : |p.1| ≤ 1 := by
      have := (Finset.mem_product.1 hp).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with g | g <;> rw [g, abs_le] <;> constructor <;>
        linarith [(band 0).1, (band 0).2]
    refine (score_slab_tail_at X zero_le_one hσ (sub_nonneg.2 a0t) a0 hr p.2).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [neg_mul]
    refine neg_le_neg ?_
    have hm' : b ^ 2 * Y / 16 ≤ min ((b * Y / 4) ^ 2 / a 0) (b * Y / 4) := by
      refine le_min ?_ ?_
      · rw [le_div_iff₀ a0]
        calc b ^ 2 * Y / 16 * a 0 ≤ b ^ 2 * Y / 16 * Y := by gcongr
          _ = (b * Y / 4) ^ 2 := by ring
      · have : b ^ 2 ≤ b := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this hY0.le, mul_pos hb hY0]
    calc l * (b ^ (2 * P) * Y) ≤ k / 16 * (b ^ 2 * Y) := by gcongr
      _ = k * (b ^ 2 * Y / 16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm' hk.le
  have c₁ : ((({u 0, -u 0} : Finset ℝ) ×ˢ sites).card : ℝ) ≤ 2 * (3 * Y) := by
    rw [Finset.card_product, Nat.cast_mul]
    have h1 : (({u 0, -u 0} : Finset ℝ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    have h2 : (sites.card : ℝ) ≤ 3 * Y := by
      have e : sites.card = 2 * m + 1 := by simp only [sites, Int.card_Icc]; omega
      rw [e]; push_cast; linarith
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by norm_num)
  have c₃ : (bonds.card : ℝ) ≤ 2 * Y := by
    have e : bonds.card = 2 * m := by simp only [bonds, Int.card_Ico]; omega
    rw [e]; push_cast; linarith
  have hlev : ∀ j, X.law.real (lev j) ≤ 1600 * Y * (2 + Y * ((4 : ℝ) ^ (P + 1)) ^ j) ^ A *
      Real.exp (-(l * (b ^ (2 * P) * Y * 4 ^ j))) := by
    intro j
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hu j
    have bj := band j
    have pos : 0 < 2 + s j := by linarith [hs1 j]
    set q := 400 * (2 + s j) ^ A * Real.exp (-(l * (b ^ (2 * P) * Y * 4 ^ j))) with hq
    have hq0 : 0 ≤ q := by positivity
    have each : ∀ y ∈ bonds, X.law.real (U j y ∪ L j y) ≤ 2 * q := fun y _ => by
      have g₁ := step j y (u (j + 1)) (β j) (u j) (by linarith) h₂ h₃ bj.2 (gap j)
        (a (j + 1)) (a j) (Or.inr rfl) (Or.inl rfl)
      have g₂ := step j y (-u j) (-β j) (-u (j + 1)) (by linarith) (neg_lt_neg h₃)
        (neg_lt_neg h₂) (by linarith) (gap' j) (a j) (a (j + 1)) (Or.inl rfl) (Or.inr rfl)
      exact (measureReal_union_le _ _).trans (by linarith)
    refine (Competition.union_real (P := X.law) bonds (fun y => U j y ∪ L j y) each).trans ?_
    refine (mul_le_mul_of_nonneg_right c₃ (by positivity)).trans (le_of_eq ?_)
    rw [hq, hsj]
    ring
  -- everything together
  refine sum b Y hb hb1 hY _ measureReal_le_one J ?_
  refine (real_event_le cover).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (Competition.union_real (P := X.law) _ ends hend).trans ?_
    refine (mul_le_mul_of_nonneg_right c₁ (by positivity)).trans (le_of_eq ?_)
    ring
  · exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => hlev j)

end TetrominoDeposition.Mix.PlainSpace
