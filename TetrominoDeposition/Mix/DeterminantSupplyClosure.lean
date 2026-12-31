/-
Le Chen. The proof of `DeterminantSupply`, L:mix-a76 with constants
common to all fractions. The order of the constants: the tolerance ε of the sum over
successful exchanges, then the constants of L:mix-exchange, then the loss exponent, then the
exponent γ, and the exponent γ/2 for the total mass last. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Determinant.Copies
public import TetrominoDeposition.Exchange.UniformClosure
public import TetrominoDeposition.Exchange.Radii.Reads
public import TetrominoDeposition.Ordered.InterfacesClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix

namespace Determinant

open Ages (Diagram)
open Exchange

/-- The cap of the truncated price and the meeting weight, as in X05 at the power 4. -/
lemma cap_four (n : ℕ) : cap 4 n = 4 * (Real.log (2+n) ^ 4) ^ 2 + 2 := by
  unfold cap
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]

/-- The meeting weight is at most two at every cut. -/
lemma meeting_two {S : Type*} [MeasurableSpace S] (X : Diagram S) (ζ : ℝ) (good : Set S) (n : ℕ)
    (l : Ordered.Offers) (o : Cut) (ω : S) :
    ((stickyFamily X (stickyHor X ζ) good).sample n l).meeting o ω ≤ 2 :=
  (D1.meeting_boundsP (α := X.α) (N := X.N) (B := X.B) (W := 0) (g := 0)
    (slackCap := stickySlack X.α (stickyHor X ζ)) (siteCap := stickySites X.α (stickyHor X ζ))
    (cell := (X.α : ℝ)⁻¹) n l o ω).2

/-- The premise on a discarded set, for the measure of the cuts before normalization. -/
lemma small_section {S : Type*} [MeasurableSpace S] {X : Diagram S} {ζ ρ : ℝ} {n : ℕ}
    (ht : cuts X.α (stickyHor X ζ n) (exchangeBulk X ζ ρ n) ≠ ⊤) {p : Cut → Prop}
    (h : ∀ᵐ o ∂stickyBulkLaw X ζ ρ n, p o) :
    ∀ᵐ o ∂(cuts X.α (stickyHor X ζ n)).restrict (exchangeBulk X ζ ρ n), p o := by
  rw [stickyBulkLaw, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero] at h
  exact ae_iff.2 (h.resolve_left (ENNReal.inv_ne_zero.2 ht))

/-- **One copy on the bulk with common constants.** The loss exponent comes before the exponent β
of the total mass. -/
lemma copies.{v} (hs : UniformScale.{v}) (hw : UniformCutWeights.{v}) (hl : UniformLateCuts.{v})
    {a b R t₀ ζ ρ K c : ℝ} (hp : PowerRatioWith.{v} a b R t₀) (hζ : 0 < ζ) (hρ : 0 < ρ)
    (hζ' : ζ < 1/2) (hK : 0 < K) (hc : 0 < c) : ∃ e : ℝ, 0 < e ∧ ∀ β : ℝ, 0 < β →
      ∃ (K' : ℝ) (n₀ : ℕ), 0 < K' ∧ 1 ≤ n₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (good : Set S),
        GoodSetP X.law X.N X.B (stickyHor X ζ) good → ∀ (n : ℕ) (A : ℝ), n₀ ≤ n → IsScale X n A →
        IsProbabilityMeasure (stickyBulkLaw X ζ ρ n) ∧ ∃ M U D Q : ℝ,
          Ordered.Estimates n e β K' (4*2) 0 (stickyVolume X ζ ρ n) M U D Q ∧
          ∀ l : Ordered.Offers, l.allowed n (A ^ 2) (exchangeGap a b ζ ρ) →
            ∀ bad : Set (Cut × S), SmallBad X ζ ρ K c n bad →
              let P := (stickyBulkLaw X ζ ρ n).prod X.law
              let x := stickyExperiment X ζ good bad n l
              ∃ u : ℝ, Ordered.TimeInput x P (stickyVolume X ζ ρ n) M U Q u ∧
                Ordered.OutsideInput x P (stickyVolume X ζ ρ n) Q u ∧
                Ordered.DiscardInput x P (stickyVolume X ζ ρ n) D := by
  obtain ⟨δ, M₂, M₃, M₄, hδ, hM₂, hM₃, hM₄, h⟩ := list_bounds hs hw hl hp hζ hρ hζ' hc
  obtain ⟨κ, hκ, hlog⟩ := log_power (4*2) one_pos
  set e := min 1 (min δ (c/4)) with he
  have e1 : e ≤ 1 := min_le_left _ _
  have eδ : e ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have ec : e ≤ c/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e, lt_min one_pos (lt_min hδ (by linarith)), fun β hβ => ?_⟩
  obtain ⟨M₁, n₁, hM₁, hn₁, h⟩ := h β hβ
  set q := (K*M₂) ^ (1/2 : ℝ) + 3*K*(4*κ+2) with hq
  set r := 1 + M₄ + M₃ with hr
  have two : ∀ᶠ n : ℕ in atTop, (2:ℝ) < (n:ℝ) ^ (ζ+ρ/8) :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 2
  obtain ⟨n₂, late⟩ := eventually_atTop.1 (hlog.and (two.and (cap_log (b₀ := 4) (by norm_num))))
  have p8 : (0:ℝ) < 2 ^ ((4:ℝ)*2) := by positivity
  have hq0 : 0 < q := by positivity
  have hr0 : 0 < r := by positivity
  refine ⟨3 + (4 * 2 ^ ((4:ℝ)*2) + 2) + M₁ + q + 2*r, n₁ + n₂, by positivity, by omega, ?_⟩
  intro S _ X good hG n A hn hA
  obtain ⟨hlog, two, hcap⟩ := late n (by omega)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have n0 : (0:ℝ) < n := by linarith
  have up := sticky_bulk_upper X hζ'.le ρ (show 1 ≤ n by omega)
  have ht := (up.trans_lt ENNReal.ofReal_lt_top).ne
  have h0 := sticky_bulk_pos X ζ ρ (show 1 ≤ n by omega) (by
    have p := Real.rpow_pos_of_pos n0 (1-ρ/8)
    have : (n:ℝ) ^ (1+ζ) = (n:ℝ) ^ (1-ρ/8) * (n:ℝ) ^ (ζ+ρ/8) := by
      rw [← Real.rpow_add n0]; congr 1; ring
    rw [this]
    nlinarith)
  have down {t : ℝ} (h : e ≤ t) : (n:ℝ) ^ (-t) ≤ (n:ℝ) ^ (-e) :=
    Real.rpow_le_rpow_of_exponent_le n1 (neg_le_neg h)
  have ne : 0 < (n:ℝ) ^ (-e) := Real.rpow_pos_of_pos n0 _
  have logn : 0 ≤ Real.log (n:ℝ) ^ ((4:ℝ)*2) := Real.rpow_nonneg (Real.log_nonneg n1) _
  have nβ : 0 < (n:ℝ) ^ β := Real.rpow_pos_of_pos n0 _
  have Mle : cap 4 n ≤ (4*κ+2) * n := by
    rw [Real.rpow_one, Real.rpow_mul (Real.log_nonneg (by linarith))] at hlog
    unfold cap
    rw [← Real.rpow_natCast]
    push_cast
    linarith
  refine ⟨normal_prob h0 ht, cap 4 n, M₁ * (n:ℝ) ^ β, q * (n:ℝ) ^ (-e), 2*r * (n:ℝ) ^ (-e),
    ⟨⟨le_rfl, measureReal_nonneg, cap_nonneg _ _, by positivity, by positivity⟩, by positivity,
      ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine (ENNReal.toReal_le_of_le_ofReal (by positivity) up).trans ?_
    gcongr
    linarith
  · exact hcap.trans (mul_le_mul_of_nonneg_right (by linarith) logn)
  · gcongr; linarith
  · gcongr; linarith
  · gcongr; linarith
  intro l hl bad hbad
  obtain ⟨mbad, E, mE, pE, hsec⟩ := hbad
  have k := h S X good hG n A (by omega) hA l hl
  have reg := regular X ζ hG n l
  set s := scaled X ((stickyFamily X (stickyHor X ζ) good).sample n l) with hsdef
  have rs : s.Regular := scaled_regular X reg
  have L0 : 0 < Real.log (2+n) ^ 4 := pow_pos (Real.log_pos (by linarith)) 4
  have two' (o : Cut) (ω : S) : s.meeting o ω ≤ 2 := meeting_two X ζ good n l o ω
  have cp (o : Cut) (ω : S) : s.capped (Real.log (2+n) ^ 4) o ω + s.meeting o ω ≤ cap 4 n := by
    rw [cap_four]
    exact add_le_add (rs.capped_cap _ o ω L0) (two' o ω)
  have dis := discarded_sets rs (show 1 ≤ n by omega) (sticky_bulk_meas X ζ ρ n) up L0 hK.le
    hM₂.le (by positivity) cp Mle k.square mbad mE (real_le pE)
    ((small_section ht hsec).mono fun o ho => real_le ho)
  have b1 : 1 * (n:ℝ) ^ (-1:ℝ) ≤ 2*r * (n:ℝ) ^ (-e) / 2 := by
    have d1 := down e1
    have : 1 * (n:ℝ) ^ (-e) ≤ r * (n:ℝ) ^ (-e) :=
      mul_le_mul_of_nonneg_right (by linarith) ne.le
    linarith
  have b2 : 1 * (n:ℝ) ^ (-1:ℝ) + M₄ * (n:ℝ) ^ (-δ) + M₃ * (n:ℝ) ^ (-1:ℝ) ≤
      2*r * (n:ℝ) ^ (-e) / 2 := by
    have d1 := down e1
    have d2 := mul_le_mul_of_nonneg_left (down eδ) hM₄.le
    have d3 := mul_le_mul_of_nonneg_left d1 hM₃.le
    rw [hr]
    linarith
  have b3 : (K*M₂) ^ (1/2 : ℝ) * (n:ℝ) ^ (-(c/4)) + 3*K*(4*κ+2) * (n:ℝ) ^ (-1:ℝ) ≤
      q * (n:ℝ) ^ (-e) := by
    rw [hq, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (down ec) (by positivity))
      (mul_le_mul_of_nonneg_left (down e1) (by positivity))
  have key := one_copy rs (sticky_bulk_meas X ζ ρ n) h0 ht mbad (M := cap 4 n)
    (U := M₁ * (n:ℝ) ^ β) (D := q * (n:ℝ) ^ (-e)) (R := 2*r * (n:ℝ) ^ (-e)) L0 (by positivity)
    (by positivity) (by positivity) (fun o ω => ⟨two' o ω, cp o ω⟩) k.total
    (k.lost.trans (ENNReal.ofReal_le_ofReal b1)) (k.outside.trans (ENNReal.ofReal_le_ofReal b2))
    (dis.trans (ENNReal.ofReal_le_ofReal b3))
  dsimp only
  rw [sticky_copy]
  exact key

/-- L:mix-a76 on the space of the clocks. -/
lemma on_clocks (hs : UniformScale.{0}) (hw : UniformCutWeights.{0}) (hl : UniformLateCuts.{0})
    (hr : UniformRadii) {a b R t₀ : ℝ} (hp : PowerRatioWith.{0} a b R t₀) :
    ∃ (ζ g γ : ℝ) (n₀ : ℕ), 0 < ζ ∧ ζ < 1/2 ∧ 0 < g ∧ 0 < γ ∧
      ∀ X : Diagram Clock, Reads X.α X.law X.N X.B →
        ∀ good : Set Clock, GoodSetP X.law X.N X.B (stickyHor X ζ) good →
        ∀ (n : ℕ) (A : ℝ), n₀ ≤ n → IsScale X n A →
        ∀ l h : Ordered.Offers, l.allowed n (A ^ 2) g → h.allowed n (A ^ 2) g →
          let x := priceTotal X (stickyHor X ζ) good n
          let y := meetTotal X (stickyHor X ζ) good n
          |x l * y h - y l * x h| ≤ 18 * (n:ℝ) ^ (-γ) := by
  obtain ⟨ρ, hρ, hρ', hr⟩ := hr a b R t₀ hp
  have hsl := Ordered.slope_pos hρ
  obtain ⟨ε, hε, he, nextStep⟩ := Ordered.conditionalInterfaces.{0,0,0,0,0}
    (Ordered.slope ρ / 2) (2 * Ordered.slope ρ) (half_pos hsl) (mul_pos (by norm_num) hsl)
  obtain ⟨C, q, K, c, j, n₁, hC, hq, hK, hc, hj, hn₁, hr⟩ := hr ρ ρ ε hρ le_rfl le_rfl hε he
  obtain ⟨e, he0, one⟩ := copies hs hw hl hp hρ hρ hρ' hK hc
  obtain ⟨hd, hu, _⟩ := Ordered.loss_margin he0
  obtain ⟨γ, hγ, finite⟩ := nextStep j C q (Ordered.lossPower e) hj hC hq hd hu
  obtain ⟨K', n₂, hK', hn₂, one⟩ := one (γ/2) (half_pos hγ)
  obtain ⟨n₃, scale⟩ := eventually_atTop.1
    (Ordered.estimate_scale hρ hρ' he0 hγ j (add_pos hK' hK) (4*2))
  refine ⟨ρ, exchangeGap a b ρ ρ, γ, n₁ + n₂ + n₃, hρ, hρ', (gap_bounds hp hρ hρ hρ'.le).1, hγ, ?_⟩
  intro X rd good hG n A hn hA l h hl hh
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨bad, small, hr⟩ := hr X rd good hG n A (by omega) hA
  obtain ⟨η, hη, hη', G, V, Y, mG, mV, ν, κ, hν, hκ, T, p, z⟩ := hr l h hl hh
  obtain ⟨hprob, M, U, D, Q, est, one⟩ := one Clock X good hG n A (by omega) hA
  obtain ⟨u, ht, ho, hd⟩ := one l hl (bad l) (small l hl)
  obtain ⟨u', ht', ho', hd'⟩ := one h hh (bad h) (small h hh)
  have est := estimates_shell n1 hK' hK est hη hη'
  obtain ⟨p1, p2, p3, p4, p5⟩ := est.pos
  exact (finite n _ η _ M U D Q p1 p2 p3 p4 p5 (scale n (by omega) _ _ _ _ _ _ est)
    Cut Clock G V Y (stickyBulkLaw X ρ ρ n) X.law ν κ _ _ u u' T p ht ht' ho ho' hd hd'
    z.support z.locality z.shells z.windows z.options z.meetings z.matching).2

end Determinant

open Determinant Exchange in
/-- **D11.** L:mix-a76 from L:mix-exchange and the bounds for the cut weights. -/
theorem determinantSupply.{v} : DeterminantSupply.{v} := by
  intro hs ⟨a, b, R, t₀, hp⟩ hw hl hr
  obtain ⟨ζ, g, γ, n₀, hζ, hζ', hg, hγ, h⟩ := on_clocks hs hw hl hr hp
  refine ⟨ζ, g, γ, 18, n₀, hζ, hζ', hg, hγ, by norm_num, ?_⟩
  intro S _ X good hG n A hn hA l k hl hk
  obtain ⟨μ, hμ, N, B, rd⟩ := Radii.readsSupply X.α X.pos
  let Y : Ages.Diagram Clock := ⟨X.α, X.pos, μ, hμ, N, B, rd.clocks⟩
  obtain ⟨G, hY⟩ := good_exists Y (stickyHor Y ζ)
  have r := h Y rd G hY n A hn (scale_same X Y rfl hA) l k hl hk
  have t := totals_same X Y rfl ζ hG hY n
  dsimp only at r ⊢
  rw [(t l).1, (t l).2, (t k).1, (t k).2]
  exact r

end TetrominoDeposition.Mix
