/-
Le Chen. D. Remove polynomial costs and absorb the dyadic sum. Adapts
Cell/FixedRecoveryClosure and Cell/FixedCountClosure. The two local estimates are still needed
to obtain the long-age inequality below.
-/
module

public import TetrominoDeposition.Sh.Spatial.CountSum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment

open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {t r : Time}

open Cell.FixedCount (fee fee_poly coefficient good_cost decay tail absorb)

lemma change_cost {A B C δ γ : ℝ} (j : ℕ) (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C)
    (hg : 0 < γ) (hd : δ ≤ γ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (x : ℝ) (v : ℝ≥0∞), 1 ≤ x →
      v ≤ ENNReal.ofReal (C * Real.exp (C * (B*x)^γ)) →
      ENNReal.ofReal (fee A x j * Real.exp (A*x^δ)) * (1+v) ≤
        ENNReal.ofReal (L * Real.exp (L*x^γ)) := by
  obtain ⟨K,_,poly⟩ := fee_poly ha j
  obtain ⟨J,hJ,_,hc'⟩ := coefficient (K := K) (L := 0) (P := 0) ha j δ
  obtain ⟨L,hL,hl⟩ := good_cost hJ hb hc hg hd
  refine ⟨L,hL,fun x v hx hv => le_trans ?_ (hl x v hx hv)⟩
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  exact (mul_le_mul_of_nonneg_right (poly x hx) (Real.exp_nonneg _)).trans
    ((le_max_right _ _).trans (hc' x hx))

lemma failure_cost {E D c β : ℝ} (j : ℕ) (he : 1 ≤ E) (hd : 1 ≤ D)
    (hc : 0 < c) (hb : 0 < β) :
    ∃ K H : ℝ, 0 < K ∧ ∀ (x : ℝ) (F : ℝ → ℝ≥0∞), H ≤ x →
      (∑' l : ℕ, (if x ≤ D*2^l then
        ENNReal.ofReal (fee E (2^l) j * Real.exp (-c * ((2:ℝ)^l)^β)) *
          F (D*2^l) else 0)) ≤ tail F K D (c/2) β x := by
  obtain ⟨K,hK,poly⟩ := fee_poly he j
  obtain ⟨R,dec⟩ := decay (K := K) hc hb
  refine ⟨K,D*R,zero_lt_one.trans_le hK,fun x F hx => ?_⟩
  unfold tail
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun l => ?_
  split
  · next hl =>
    have hu : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
    have hr := le_of_mul_le_mul_left (hx.trans hl) (zero_lt_one.trans_le hd)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_natCast_mul (by norm_num)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    refine (mul_le_mul_of_nonneg_right (poly _ hu) (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (dec _ hu hr) (by positivity)
  · simp

/-- At order j+1 the good contribution uses only order j. The
exceptional one uses order j+1 at larger allowances for this same
cut. The finite cap can depend on that cut. -/
theorem orders_of_sums (hw : WordLaw) (hm : PathMaxima) (hs : ScoreMaxima)
    (hrd : AnchorReader.{u}) (ha : AnchorMoments.{u}) {δ γ β : ℝ} (hg : 0 < γ)
    (hdg : δ ≤ γ) (hgb : γ < β)
    (hstep : ∀ j : ℕ, ∃ A E B D c H U p : ℝ,
      1 ≤ A ∧ 1 ≤ E ∧ 1 ≤ B ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧ 0 ≤ U ∧ 0 ≤ p ∧
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (M : S → Counts), Clocks P M → ∀ t r : Time, r ≤ t → ∀ h : ℝ, H ≤ h →
          U*h^p < (r:ℝ) →
          mass P M t r (j+1) h ≤
            ENNReal.ofReal (fee A h j * Real.exp (A*h^δ)) * (1 + mass P M t r j (B*h)) +
            ∑' l : ℕ, (if h ≤ D*2^l then
              ENNReal.ofReal (fee E (2^l) j * Real.exp (-c * ((2:ℝ)^l)^β)) *
                mass P M t r (j+1) (D*2^l) else 0)) :
    ∀ j : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (M : S → Counts), Clocks P M → ∀ t r : Time, r ≤ t → ∀ h : ℝ, 1 ≤ h →
          mass P M t r j h ≤ ENNReal.ofReal (C * Real.exp (C*h^γ)) := by
  intro j
  induction j with
  | zero =>
    refine ⟨1,le_rfl,fun S _ P _ M _ t r _ h hh => ?_⟩
    have hx : 1 ≤ Real.exp (h^γ) := Real.one_le_exp_iff.mpr (by positivity)
    simpa [mass] using ENNReal.ofReal_le_ofReal hx
  | succ j ih =>
    obtain ⟨C,hC,hprev⟩ := ih
    obtain ⟨A,E,B,D,c,H,U,p,hA,hE,hB,hD,hc,hH,hU,hp,hrec⟩ := hstep j
    obtain ⟨L,hL,good⟩ := change_cost j hA hB hC hg hdg
    obtain ⟨K,T,hK,bad⟩ := failure_cost j hE hD hc (hg.trans hgb)
    have hj : 1 ≤ j+1 := Nat.succ_pos j
    obtain ⟨J,hJ,small⟩ := mass_short hw hm hs hrd ha hj hU hp hg
    obtain ⟨R,hR,boot⟩ := absorb hK (zero_lt_one.trans_le hD) (half_pos hc) hg hgb
      (hL.trans_le (le_max_left L J)) (hH.trans (le_max_left H T))
    refine ⟨R,hR,?_⟩
    intro S _ P _ M hM t r hr h hh
    refine boot _ (fun _ => True) (mass_mono hm hrd hM t r (j+1))
      (fun _ _ _ => trivial) (mass_cap hw hm hs hrd ha hM hr hj) ?_ h hh trivial
    intro x hx _
    have hxH := (le_max_left H T).trans hx
    have hx1 := hH.trans hxH
    have hx0 := zero_le_one.trans hx1
    rcases le_or_gt (r:ℝ) (U*x^p) with hsmall | hlarge
    · refine (small S P M hM t r hr x hx1 hsmall).trans (le_trans ?_ le_self_add)
      exact ENNReal.ofReal_le_ofReal (envelope_mono hJ.le (le_max_right L J) hx0)
    · refine (hrec S P M hM t r hr x hxH hlarge).trans (add_le_add ?_
        (bad x _ ((le_max_right H T).trans hx)))
      have hxB := hx1.trans (le_mul_of_one_le_left hx0 hB)
      refine (good x _ hx1 (hprev S P M hM t r hr (B*x) hxB)).trans ?_
      exact ENNReal.ofReal_le_ofReal (envelope_mono hL.le (le_max_left L J) hx0)

end TetrominoDeposition.Sh.AnchorMoment
