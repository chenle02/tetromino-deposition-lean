/-
Le Chen. One good change above the cut, on the best continuation from a
near site i. All new winners at the cut are close to i, and every old near site far from i
stays near with a larger allowance. So the number of near sites falls by at most a multiple of
the reach. Book, Chapter 19, L:mix-count.
-/
module

public import TetrominoDeposition.Mix.LateWins
public import TetrominoDeposition.Mix.SiteSwap
public import TetrominoDeposition.Mix.CountWeight

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.Competition

/-- **One change above the cut.** -/
theorem count_wins {T r r₀ r₁ a b : Time} {R h β W : ℝ} {x₀ x i y : ℤ}
    {n n' : Counts} {w w' : Noise} {d g : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hra : r ≤ a) (hab : a ≤ b) (hb : b ≤ r₀) (hr : r₀ ≤ r₁) (hrT : r₁ ≤ T) (hh : 1 ≤ h)
    (hβ : 10^10 * h ≤ β) (hβ' : β ≤ 2 * 10^10 * h) (hW0 : 0 ≤ W) (hW : W + 1 ≤ h) (hhR : h ≤ R)
    (hβR : β / 10^5 ≤ R) (hg : 0 ≤ g)
    (old : good n ∧ ∀ i, IsCadlag (w i)) (new : good n' ∧ ∀ i, IsCadlag (w' i))
    (same : SameOutside a b x₀ W n n' w w')
    (slab : GoodSlab d n w a b x₀ R W h 100 g (β / (10^5 * (g + 500))))
    (path : OldPath d n w a b r₀ r₁ x₀ x g (300 * h) (β / 10^5))
    (change : GoodChange d n' w' a b x₀ W g β (3*β) (0.995*β))
    (hx : |(x₀:ℝ) - i| ≤ 130 * R) (calm : CalmAround R r r₁ i (132 * R) n w)
    (hxn : siteNear d n w T r₁ y h x) :
    (∀ z, siteNear d n' w' T r y 0 z → |(z:ℝ) - i| ≤ 161 * R) ∧
      ∀ k, siteNear d n w T r y h k →
        siteNear d n' w' T r y (7 * 10^10 * h) k ∨ |(k:ℝ) - i| ≤ 161 * R := by
  obtain ⟨n1,n2⟩ := touch_room hh hβ hW hg
  have hR0 : 0 ≤ R := by linarith
  have hβ0 : 0 < β := by linarith
  have hb1 : b ≤ r₁ := hb.trans hr
  have hbT : b ≤ T := hb1.trans hrT
  have P : SlabPair d n n' w w' a b x₀ R W h 100 g (β / (10^5 * (g + 500))) :=
    ⟨hd,hd1,old.1,new.1,old.2,new.2,hW0,hW.trans hhR,by linarith,by norm_num,hg,by positivity,
      same,slab⟩
  -- a site to which the old clocks lead from the box is close to i
  have close : ∀ j : ℤ, (∃ (s : Time) (f : Bool) (z : ℤ) (c : List ℤ) (q : ℝ), a ≤ s ∧ s ≤ b ∧
      before f r s ∧ |(z:ℝ) - x₀| ≤ W + 1 ∧ NoiseRoute d n w r f s z c j q) →
        |(j:ℝ) - i| ≤ 161 * R := by
    rintro j ⟨s,f,z,c,q,-,h2,h3,h4,h5⟩
    have hz : |(z:ℝ) - i| ≤ 131 * R := by
      calc |(z:ℝ) - i| = |((z:ℝ) - x₀) + (x₀ - i)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have t := (calm z (by linarith)).calmer hd hd1 (Finset.mem_singleton_self z)
      ⟨before_le h3,h2.trans hb1⟩ ⟨le_rfl,before_le h3⟩ h5
    calc |(j:ℝ) - i| = |((j:ℝ) - z) + (z - i)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith [t.1])
  have gain := P.raise hab hb hr hβR path change (Or.inl rfl)
  have rise := same.rise new.1 old.2 new.2 old.1 hb1 hrT hxn gain
  have up : pathRest d n w T y < pathRest d n' w' T y := by linarith
  have top := P.rest_le (H := 3*β) (by linarith) hab hbT change.one y
  refine ⟨fun z hz => close z
    (same.winner_high old.1 new.1 old.2 new.2 hab hra hbT up hz),fun k hk => ?_⟩
  exact (same.keep_high new.1 old.2 new.2 old.1 hab hra hbT (h' := 7 * 10^10 * h)
    (by linarith) hk).imp_right (close k)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T r : Time}

/-- The weight of the site i after a change: all winners lie within D of i, and the number of near
sites is raised by the sites that can be lost. -/
def hitWeight (T r : Time) (y : ℤ) (h : ℝ) (D j : ℕ) (i : ℤ) (x : ClockField) : ℝ≥0∞ :=
  (winnersAt X T r y D i).indicator 1 x * (winCount X T r y h x + (2*D+1 : ℕ)) ^ j

lemma hitWeight_meas (T r : Time) (y : ℤ) (h : ℝ) (D j : ℕ) (i : ℤ) :
    Measurable (hitWeight X T r y h D j i) :=
  (measurable_one.indicator (winnersAt_meas X T r y D i)).mul
    (((winCount_meas X T r y h).add_const _).pow_const j)

/-- The sum over the sites. -/
lemma hitWeight_sum (hr : r ≤ T) (y : ℤ) (h : ℝ) (D j : ℕ) :
    ∑' i : ℤ, ∫⁻ ω, hitWeight X T r y h D j i (clocksOf X.N X.B ω) ∂X.law ≤
      ((2*D+1) * (2*D+2) ^ j : ℕ) * (1 + winnerMoment X T r y j h) := by
  have mc := Cell.clocks_meas X.clocks
  have split : ∀ c : ℝ≥0∞, (c + (2*D+1 : ℕ)) ^ j ≤ ((2*D+2 : ℕ) : ℝ≥0∞) ^ j * (1 + c ^ j) := by
    intro c
    have h1 : c + (2*D+1 : ℕ) ≤ ((2*D+2 : ℕ) : ℝ≥0∞) * max 1 c := by
      calc c + (2*D+1 : ℕ) ≤ max 1 c + (2*D+1 : ℕ) * max 1 c :=
            add_le_add (le_max_right _ _) (le_mul_of_one_le_right zero_le (le_max_left _ _))
        _ = _ := by push_cast; ring
    refine (pow_le_pow_left₀ zero_le h1 j).trans ?_
    rw [mul_pow]
    refine mul_le_mul_right ?_ _
    rcases le_total 1 c with g | g
    · rw [max_eq_right g]; exact le_add_self
    · rw [max_eq_left g, one_pow]; exact le_self_add
  rw [← lintegral_tsum (f := fun (i : ℤ) ω => hitWeight X T r y h D j i (clocksOf X.N X.B ω))
    fun i => ((hitWeight_meas X T r y h D j i).comp mc).aemeasurable]
  calc _ ≤ ∫⁻ ω, ((2*D+1) * (2*D+2) ^ j : ℕ) *
          (1 + winCount X T r y h (clocksOf X.N X.B ω) ^ j) ∂X.law := by
        refine lintegral_mono fun ω => ?_
        simp only [hitWeight]
        rw [ENNReal.tsum_mul_right]
        refine (mul_le_mul' (winnersAt_sum X T r y D _) (split _)).trans (le_of_eq ?_)
        push_cast
        ring
    _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          winCount_moment X hr]

/-- The number of near sites falls by at most the sites within D of i. -/
lemma lost_count {x x' : ClockField} {y i : ℤ} {h h' : ℝ} {D : ℕ}
    (hs : ∀ k ∈ siteSet x (X.physical r) (X.physical T) y (h / X.d),
      k ∈ siteSet x' (X.physical r) (X.physical T) y (h' / X.d) ∨ |k - i| ≤ (D:ℤ)) :
    winCount X T r y h x ≤ winCount X T r y h' x' + (2*D+1 : ℕ) := by
  have sub : siteSet x (X.physical r) (X.physical T) y (h / X.d) ⊆
      siteSet x' (X.physical r) (X.physical T) y (h' / X.d) ∪
        ((Finset.Icc (i - D) (i + D) : Finset ℤ) : Set ℤ) := by
    intro k hk
    refine (hs k hk).imp id fun q => Finset.mem_coe.2 (Finset.mem_Icc.2 ?_)
    have := abs_le.1 q
    constructor <;> omega
  have g := (encard_le_encard sub).trans (encard_union_le _ _)
  rw [encard_coe_eq_coe_finsetCard, Int.card_Icc, show (i + D + 1 - (i - D)).toNat = 2*D+1 by
    omega] at g
  have := ENat.toENNReal_le.2 g
  rwa [ENat.toENNReal_add, ENat.toENNReal_coe] at this

lemma winWeight_le (y : ℤ) (h : ℝ) (j : ℕ) (i : ℤ) (x : ClockField) :
    winWeight X T r y h 0 0 j i x ≤ winCount X T r y h x ^ j := by
  rw [winWeight_eq]
  refine (indicator_le_self' (fun _ _ => zero_le) i).trans (le_of_eq ?_)
  rw [Nat.cast_zero, add_zero]

lemma winWeight_off {y : ℤ} {h : ℝ} (j : ℕ) {i : ℤ} {x : ClockField}
    (hi : i ∉ siteSet x (X.physical r) (X.physical T) y (h / X.d)) :
    winWeight X T r y h 0 0 j i x = 0 := by
  rw [winWeight_eq]
  refine indicator_of_notMem ?_ _
  rintro ⟨k,hk,hik⟩
  obtain rfl : i = k := by
    have := abs_nonpos_iff.1 (by simpa using hik : |i - k| ≤ 0)
    omega
  exact hi hk

end TetrominoDeposition.Mix
