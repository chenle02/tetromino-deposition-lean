/-
Le Chen. The starts of the lists lie within the horizon, from one size on
that is common to all fractions, and events of small probability carry little weight. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearCuts.Weight

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix.NearCuts

open Ages (Diagram)
open Exchange

/-- All starts are within the diameter of the lists. -/
lemma lists_start {l : Ordered.Offers} {C₀ c₀ n W g T : ℝ} (h : CutLists C₀ c₀ n W g l)
    (hT : C₀ * n ^ g * W ≤ T) (h0 : 0 ≤ T) : StartsIn T l := by
  obtain ⟨hz,h⟩ := h
  have hlt (k) : (l.site k : ℝ) < l.j := by exact_mod_cast (h k).1
  rcases hz with hz | ⟨i,hi⟩
  · rw [StartsIn,hz]
    simp only [hz,Int.cast_zero] at h hlt
    refine ⟨by simpa using h0,fun k => ⟨(h k).1,abs_le.2 ⟨?_,?_⟩⟩⟩
    · linarith [(h k).2.2]
    · linarith [hlt k]
  · have hj := (h i).2.2
    have hp := hlt i
    rw [hi,Int.cast_zero] at hj hp
    refine ⟨abs_le.2 ⟨by linarith,by linarith⟩,fun k => ⟨(h k).1,abs_le.2 ⟨?_,?_⟩⟩⟩
    · linarith [(h k).2.2]
    · linarith [hlt k]

/-- A constant is below any positive power from some size on. -/
lemma const_power (C : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ e :=
  ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

/-- The gap exponent is positive and at most 1 - 2b. -/
lemma gap_pos {a b R t₀ : ℝ} (h : PowerRatioWith.{v} a b R t₀) :
    0 < gapPower a b ∧ gapPower a b ≤ a ∧ gapPower a b ≤ 1 - 2 * b := by
  obtain ⟨ha,_,hb,_⟩ := h
  exact ⟨lt_min ha (by linarith),min_le_left _ _,min_le_right _ _⟩

/-- C₀ n^g A_n² ≤ n for all g ≤ η/4, from one size on. -/
lemma starts_room (hs : UniformScale.{v}) {a b R t₀ : ℝ} (h : PowerRatioWith.{v} a b R t₀)
    {C₀ : ℝ} (hC : 0 ≤ C₀) : ∀ᶠ n : ℕ in atTop, ∀ (S : Type v) [MeasurableSpace S]
      (X : Diagram S) (A : ℝ), IsScale X n A → ∀ g ∈ Icc 0 (gapPower a b / 4),
        C₀ * (n : ℝ) ^ g * A ^ 2 ≤ n := by
  obtain ⟨_,_,s₀,_,_,h1,hs⟩ := hs
  obtain ⟨hη,-,hηb⟩ := gap_pos h
  obtain ⟨ha,hab,hb,hR,ht,h⟩ := h
  set r := max s₀ t₀
  have hr1 : 1 ≤ r := h1.trans (le_max_left _ _)
  have he : 0 < 3 * gapPower a b / 4 := by linarith
  filter_upwards [const_power (C₀ * (R ^ 2 * r)) he,eventually_ge_atTop ⌈r⌉₊] with n hn hnr
  intro S _ X A hA g hg
  have hrn : r ≤ n := (Nat.le_ceil r).trans (by exact_mod_cast hnr)
  have hn1 : (1 : ℝ) ≤ n := hr1.trans hrn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨⟨A₀,hA₀,-⟩,hb₀⟩ := hs S X r (le_max_left _ _)
  have hroot := (hb₀ A₀ hA₀).2
  have hA₁ : 0 < A₀ := by linarith [hA₀.1]
  have hA₂ : 0 < A := by linarith [hA.1]
  have hq := (h S X r n A₀ A (le_max_right _ _) hrn hA₀ hA).2.1
  rw [div_le_iff₀ hA₁] at hq
  have hsq : A₀ ^ 2 ≤ r := by
    calc _ ≤ Real.sqrt r ^ 2 := by gcongr
      _ = r := Real.sq_sqrt (by linarith)
  have hdiv : (n / r : ℝ) ^ b ≤ (n : ℝ) ^ b :=
    Real.rpow_le_rpow (by positivity) (div_le_self hn0.le hr1) (by linarith)
  have hA2 : A ^ 2 ≤ R ^ 2 * r * (n : ℝ) ^ (2 * b) := by
    calc A ^ 2 ≤ (R * (n / r) ^ b * A₀) ^ 2 := by gcongr
      _ = R ^ 2 * A₀ ^ 2 * ((n / r) ^ b) ^ 2 := by ring
      _ ≤ R ^ 2 * r * ((n : ℝ) ^ b) ^ 2 := by gcongr
      _ = _ := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ b),← Real.rpow_mul hn0.le]
        push_cast
        rw [mul_comm b 2]
  have hgn : (n : ℝ) ^ g ≤ (n : ℝ) ^ (gapPower a b / 4) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hg.2
  calc _ ≤ C₀ * (n : ℝ) ^ (gapPower a b / 4) * (R ^ 2 * r * (n : ℝ) ^ (2 * b)) := by gcongr
    _ = C₀ * (R ^ 2 * r) * ((n : ℝ) ^ (gapPower a b / 4) * (n : ℝ) ^ (2 * b)) := by ring
    _ ≤ (n : ℝ) ^ (3 * gapPower a b / 4) *
        ((n : ℝ) ^ (gapPower a b / 4) * (n : ℝ) ^ (2 * b)) := by gcongr
    _ = (n : ℝ) ^ (gapPower a b + 2 * b) := by
        rw [← Real.rpow_add hn0,← Real.rpow_add hn0]
        congr 1
        ring
    _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    _ = n := Real.rpow_one _

/-- The power of the probability that makes a weight of order p at most n^(-J). -/
def rarePower (C₀ p J : ℝ) : ℝ := 8 * p * C₀ + 2 * p * J + 2

lemma rarePower_pos {C₀ p J : ℝ} (hC : 0 ≤ C₀) (hp : 1 ≤ p) (hJ : 0 ≤ J) :
    0 < rarePower C₀ p J := by unfold rarePower; positivity

/-- From crude moments of order 2p to small weights on rare events. -/
lemma rare_of_moment {C₀ p J B : ℝ} (hp : 1 ≤ p) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ≥0∞) (N : ℝ),
      Measurable Z → 0 ≤ N → N ≤ (n : ℝ) ^ C₀ →
      ∫⁻ ω, Z ω ^ (2 * p) ∂P ≤ ENNReal.ofReal (B * N ^ (4 * (2 * p))) →
      ∀ E : Set Ω, P E ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (-rarePower C₀ p J)) →
        ∫⁻ ω in E, Z ω ^ p ∂P ≤ ENNReal.ofReal (((n : ℝ) ^ (-J)) ^ p) := by
  filter_upwards [const_power ((2 * B) ^ (1/2 : ℝ)) one_pos,eventually_ge_atTop 1] with n hn h1
  intro Ω _ P Z N hZ hN hNn hM E hE
  have n0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hM' : ∫⁻ ω, Z ω ^ (2 * p) ∂P ≤ ENNReal.ofReal (B * (n : ℝ) ^ (8 * p * C₀)) := by
    refine hM.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hB.le))
    calc _ ≤ ((n : ℝ) ^ C₀) ^ (4 * (2 * p)) := Real.rpow_le_rpow hN hNn (by positivity)
      _ = _ := by rw [← Real.rpow_mul n0.le]; congr 1; ring
  refine (event_power P E hZ n0 (by norm_num) hB.le hE hM').trans (ENNReal.ofReal_le_ofReal ?_)
  calc _ ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((-rarePower C₀ p J + 8 * p * C₀) / 2) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add n0,← Real.rpow_mul n0.le]
      congr 1
      unfold rarePower
      ring

/-- **The weight on rare events**, one threshold for all fractions. -/
lemma rare_weight.{v} {C₀ p J : ℝ} (hp : 1 ≤ p) : ∀ᶠ n : ℕ in atTop,
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ) (good : Set S),
      GoodSetP X.law X.N X.B hor good → ∀ l : Ordered.Offers, 1 ≤ X.α * hor n →
        X.α * hor n ≤ (n : ℝ) ^ C₀ → StartsIn (X.α * hor n) l →
          ∀ E : Set S, X.law E ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (-rarePower C₀ p J)) →
            ∫⁻ ω in E, stickyMass X (stickyFamily X hor good) n
              ((stickyFamily X hor good).sample n l) univ ω ^ p ∂X.law ≤
                ENNReal.ofReal (((n : ℝ) ^ (-J)) ^ p) := by
  obtain ⟨B,hB,h⟩ := mass_moment.{v} (q := 2 * p) (by linarith)
  filter_upwards [rare_of_moment (C₀ := C₀) (J := J) hp hB] with n hn S _ X hor good hG l h1 h2 hl
  have hh : 0 ≤ hor n := (pos_of_mul_pos_right (by linarith) X.pos.le).le
  exact hn X.law _ _ (mass_meas X (regular X hG hh l) _ n univ) (by linarith) h2
    (h X hor good hG n l h1 hl)

end TetrominoDeposition.Mix.NearCuts
