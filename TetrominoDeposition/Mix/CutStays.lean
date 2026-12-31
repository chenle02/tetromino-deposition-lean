/-
Le Chen. Proof of D9 of plan (c), for L:mix-options: the motion near one cut. The
fixed-fraction lemma `System.stays_at` has one bound for the duration and the starts. Here the
duration is physical and the starts are sites, so the two bounds are separate. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.CutOptionsTarget
public import TetrominoDeposition.Exchange.OptionsStays
import TetrominoDeposition.Mix.CutSizes
import TetrominoDeposition.Mix.CutWitness.Price
import TetrominoDeposition.Exchange.OptionsScales
import TetrominoDeposition.Exchange.PriceTable.PosMeas
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

universe v

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange Shells PriceSample
open Shells.Variables (radius indices)
open System

/-- Part 2 at one radius r with units W and B, from the estimate of offered paths with the bound N
for the duration and M for the starts. -/
theorem stays_offered {s : System} (hA : s.Admissible) {L e w v r W B T K Λ δ w₀ N M : ℝ}
    (hN : s.NearCut L e w) (hr : 0 < r) (hT : 8 ≤ T)
    (hLB : 5*L ≤ B) (hw : w ≤ K*W) (hw' : w ≤ w₀/2*W)
    (hb : ∀ J, mABot s.counts s.bits s.hor.toNNReal (s.offers J) ≠ ⊥)
    (h1 : r ≤ s.hor) (h2 : s.hor ≤ N)
    (hsite : ∀ J k, |((s.offers J).site k:ℝ) - s.cut.2| ≤ M)
    (hP : ∀ o ∈ sixOptions, OfferedPaths s.axis o v r W B T K Λ δ (w₀/2) N M)
    {h : ℝ} (hhδ : h ≤ δ) (hhT : h ≤ T) : s.Stays L (8*r) (Λ*W) (h*r) (w₀*W) := by
  intro o ho J p c hr' hs a ha
  have hp := hr'.1
  have hdur : p.duration = s.hor := by
    rw [History.duration,hp.2.1,hp.2.2]
    change s.rest - -s.cut.1 = _
    rw [rest]; ring
  have hz : p.On o (before 0) := ⟨.inl rfl,by rw [hp.2.1]; exact left_zero hA,by
    rw [hp.2.2]; exact (before_between.trans between_after).le.trans (zero_right hA)⟩
  have hsz := (hN o ho J p c hr').2 hs (before 0) hz rfl
  have hC := hP o ho (s.offers J).size (fun k => (s.offers J).site k - s.cut.2) (s.offers J).offer
    (fun k => by
      change |(((s.offers J).site k - s.cut.2 : ℤ):ℝ)| ≤ M
      push_cast
      exact hsite J k) p (by rw [hdur]; exact h1) (by rw [hdur]; exact h2)
    (by rw [hp.2.1]; change -s.cut.1 ≤ 0; linarith [hA.time.1])
    (by rw [hp.2.2]; exact (rest_pos hA).le)
    (competes hA hr' (by linarith) (hb J))
    ⟨before 0,hz,by
      change |(0:ℝ)| ≤ T*r
      rw [abs_zero]; positivity,hsz.trans hw⟩
  have h8 : 8*r ≤ T*r := by gcongr
  refine ⟨fun h3 => hC.1 a ha (h3.trans h8),fun h3 => ?_⟩
  have hhr : h*r ≤ T*r := by gcongr
  have hnt : Variables.nearTime (T*r) a := h3.le.trans hhr
  have hn0 : Variables.nearTime (T*r) (before 0) := by
    change |(0:ℝ)| ≤ T*r
    rw [abs_zero]; positivity
  have hhr' : h*r ≤ δ*r := by gcongr
  have h4 : |(p.site a:ℝ) - p.site (before 0)| ≤ w₀/2*W := by
    rcases le_total a (before 0) with h5 | h5
    · have h6 := (hC.2 a (before 0) ha hz h5 hnt hn0).2 (by
        change 0 - time a ≤ _
        have := neg_abs_le (time a)
        linarith)
      rwa [abs_sub_comm]
    · exact (hC.2 (before 0) a hz ha h5 hn0 hnt).2 (by
        change time a - 0 ≤ _
        have := le_abs_self (time a)
        linarith)
  have h5 := abs_sub_abs_le_abs_sub (p.site a:ℝ) (p.site (before 0))
  have : w₀/2*W + w₀/2*W = w₀*W := by ring
  linarith

/-- The sizes for the motion. The scale at r is compared with the one at the least radius by the
power ratio, so it need not be monotone. -/
theorem stays_sizes (HS : UniformScale.{v}) {a b R t₀ : ℝ} (hR : PowerRatioWith.{v} a b R t₀)
    {ρ c : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1/2) (hc : 0 < c) (K w₀ : ℝ) :
    ∃ n₁ : ℕ, 0 < K → 0 < w₀ → ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ),
      ScaleFrom X t₀ A → ∀ n : ℕ, n₁ ≤ n → 3 ≤ n ∧ ∀ r : ℝ, (n:ℝ) ^ (1 - ρ/2) ≤ r →
        5 * Real.log (2 + n) ^ 4 ≤ A r ∧
        (n:ℝ) ^ (-c) * A ((n:ℝ) ^ (1 - ρ/2)) ^ 2 ≤ K * A r ^ 2 ∧
        (n:ℝ) ^ (-c) * A ((n:ℝ) ^ (1 - ρ/2)) ^ 2 ≤ w₀/2 * A r ^ 2 := by
  obtain ⟨k,q,s₀,hk,hq,hs₀,hs⟩ := HS
  obtain ⟨ha,-,-,hR1,-,hratio⟩ := hR
  obtain ⟨n₁,h₁⟩ := large_size (c := k/5) hρ hρ' hq (by linarith) (max s₀ t₀) 0
  obtain ⟨n₂,h₂⟩ := eventually_atTop.mp (((tendsto_rpow_atTop hc).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (max (R^2/K) (R^2/(w₀/2))))
  refine ⟨max n₁ n₂,fun hK hw S _ X A hA n hn => ?_⟩
  have L := h₁ n ((le_max_left _ _).trans hn)
  have h4 : max (R^2/K) (R^2/(w₀/2)) ≤ (n:ℝ) ^ c := h₂ n ((le_max_right _ _).trans hn)
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < 3 by norm_num).trans_le L.three
  refine ⟨L.three,fun r hr => ?_⟩
  set m := (n:ℝ) ^ (1 - ρ/2) with hm
  have m0 : 0 < m := Real.rpow_pos_of_pos n0 _
  obtain ⟨a1,a2⟩ := max_le_iff.mp L.ages
  have sm := hA m a2
  have sr := hA r (a2.trans hr)
  have r0 : 0 < A r := one_pos.trans_le sr.1
  have M0 : 0 < A m := one_pos.trans_le sm.1
  have hAA : A m ≤ R * A r := by
    have h5 := (hratio S X _ _ _ _ a2 hr sm sr).1
    have h6 : 1 ≤ (r/m) ^ a := Real.one_le_rpow ((one_le_div m0).mpr hr) ha.le
    rw [div_le_div_iff₀ (by linarith) M0] at h5
    nlinarith
  have hsq : A m ^ 2 ≤ R^2 * A r ^ 2 :=
    (pow_le_pow_left₀ M0.le hAA 2).trans_eq (by ring)
  have key {u : ℝ} (hu : 0 < u) (h : R^2/u ≤ (n:ℝ) ^ c) : (n:ℝ) ^ (-c) * A m ^ 2 ≤ u * A r ^ 2 := by
    have h7 : (n:ℝ) ^ (-c) * R^2 ≤ u := by
      rw [Real.rpow_neg n0.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos n0 _)]
      rwa [div_le_iff₀ hu] at h
    calc _ ≤ (n:ℝ) ^ (-c) * (R^2 * A r ^ 2) := by gcongr
      _ = (n:ℝ) ^ (-c) * R^2 * A r ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine ⟨?_,key hK ((le_max_left _ _).trans h4),key (by linarith) ((le_max_right _ _).trans h4)⟩
  have h8 := ((hs S X r (a1.trans hr)).2 _ sr).1
  have h9 : m ^ q ≤ r ^ q := Real.rpow_le_rpow m0.le hr hq.le
  have h10 := L.slack
  nlinarith

/-- The motion at one cut, from the bounds at the cut. -/
theorem motion_at {S : Type v} [MeasurableSpace S] (X : Diagram S) {hor : ℕ → ℝ} {n : ℕ}
    {l : Ordered.Offers} {o : Cut} {ω : S} {A : ℝ → ℝ} {ρ ζ e w T K Λ δ w₀ : ℝ} (hn : 3 ≤ n)
    (hρ : 0 < ρ) (hζ : 0 < ζ) (hζ' : ζ < 1/2) (hhor : X.α * hor n = (n:ℝ) ^ (1 + ζ))
    (hl : StartsIn ((n:ℝ) ^ (1 + ζ)) l) (ho : |(o.2:ℝ)| ≤ (n:ℝ) ^ (4:ℝ)) (hT : 8 ≤ T)
    (hsize : ∀ r : ℝ, (n:ℝ) ^ (1 - ρ/2) ≤ r →
      5 * Real.log (2 + n) ^ 4 ≤ A r ∧ w ≤ K * A r ^ 2 ∧ w ≤ w₀/2 * A r ^ 2) (hρ' : ρ < 1/2)
    (hnear : ∀ Y, (cutSystem X hor n l o ω Y).Admissible →
      (cutSystem X hor n l o ω Y).NearCut (cutSlack X n) e w) :
    CutMotion X A hor n l ρ T K Λ δ w₀ o ω := by
  intro Y hY j hj r hP h h0 hhδ hh8
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by linarith
  have n0 : (0:ℝ) < n := by linarith
  have hα := X.pos
  have hd := CutWitness.root_pos X
  have up {x y : ℝ} (h : x ≤ y) : (n:ℝ) ^ x ≤ (n:ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le n1 h
  obtain ⟨r1,r2⟩ := radius_range (by linarith) n1 hj
  have hr : 0 < r := (Real.rpow_pos_of_pos n0 _).trans_le r1
  obtain ⟨k1,k2,k3⟩ := hsize r r1
  have e' : hor n = (n:ℝ) ^ (1 + ζ) / X.α := by rw [← hhor,mul_div_cancel_left₀ _ hα.ne']
  have hsum : (n:ℝ) ^ (1 + ζ) + (n:ℝ) ^ (4:ℝ) ≤ (n:ℝ) ^ (6:ℝ) := by
    have b1 : (n:ℝ) ^ (1 + ζ) ≤ (n:ℝ) ^ (4:ℝ) := up (by linarith)
    have b2 : (n:ℝ) ^ (6:ℝ) = (n:ℝ) ^ 2 * (n:ℝ) ^ (4:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_add n0]
      norm_num
    have b3 : 2 * (n:ℝ) ^ (4:ℝ) ≤ (n:ℝ) ^ 2 * (n:ℝ) ^ (4:ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg n0.le _)
    rw [b2]
    linarith
  refine stays_offered (N := (n:ℝ) ^ (6:ℝ) / X.α) (M := (n:ℝ) ^ (6:ℝ)) hY (hnear Y hY)
    (div_pos hr hα) hT ?_ k2 k3 (fun J => PriceTable.mABot_ne_bot_of_good hY.good _) ?_ ?_ ?_ hP
    hhδ (hh8.trans hT)
  · rw [cutSlack,← mul_div_assoc]
    exact div_le_div_of_nonneg_right k1 hd.le
  · change r / X.α ≤ hor n
    rw [e']
    exact div_le_div_of_nonneg_right (r2.trans (up (by linarith))) hα.le
  · change hor n ≤ _
    rw [e']
    exact div_le_div_of_nonneg_right (up (by linarith)) hα.le
  · intro J k
    change |_ - (o.2:ℝ)| ≤ _
    have h5 : |(((cutSystem X hor n l o ω Y).offers J).site k:ℝ)| ≤ (n:ℝ) ^ (1 + ζ) := by
      cases J with
      | true => exact (hl.2 k).2
      | false => exact hl.1
    exact (abs_sub _ _).trans (by linarith)

end TetrominoDeposition.Mix
