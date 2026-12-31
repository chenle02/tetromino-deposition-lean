/-
Le Chen. Proof of L:mix-many, first part: the failure test of one
cylinder, with a tolerance and a first radius common to all fractions, and with the prices of
one list. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutMeetingsTarget
public import TetrominoDeposition.Exchange.OptionsPrices
import TetrominoDeposition.Exchange.OptionsFail
import TetrominoDeposition.Speed.RandomSlopeZero
import TetrominoDeposition.Speed.StrictSpeedClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.Many

open Ages (Diagram)
open Cell (AxisZ)
open Exchange
open Exchange.FailBox
open Shells

universe v

/-- The scale does not decrease with the age, since the gain of the speed is convex. -/
lemma scale_mono {S : Type*} [MeasurableSpace S] (X : Diagram S) {r t A B : ℝ} (hr : 0 < r)
    (hrt : r ≤ t) (hA : IsScale X r A) (hB : IsScale X t B) : A ≤ B := by
  by_contra! h
  have hB0 : 0 < B := one_pos.trans_le hB.1
  have hA0 : 0 < A := hB0.trans h
  have hc := (Speed.speed_convex X).2 (mem_univ 0) (mem_univ (1/B))
    (show 0 ≤ 1 - B/A from sub_nonneg.2 ((div_le_one hA0).2 h.le))
    (show 0 ≤ B/A by positivity) (by ring)
  have e : (1 - B/A) • (0:ℝ) + (B/A) • (1/B) = 1/A := by simp only [smul_eq_mul]; field_simp; ring
  rw [e] at hc
  simp only [smul_eq_mul] at hc
  have hg := Speed.speed_gain X (one_div_pos.2 hB0)
  have h1 : X.speed (1/A) - X.speed 0 ≤ B/A * (X.speed (1/B) - X.speed 0) := by linarith
  have h2 : A ≤ B/A * B := by
    calc A = r * (X.speed (1/A) - X.speed 0) := hA.2.symm
      _ ≤ r * (B/A * (X.speed (1/B) - X.speed 0)) := mul_le_mul_of_nonneg_left h1 hr.le
      _ ≤ t * (B/A * (X.speed (1/B) - X.speed 0)) :=
          mul_le_mul_of_nonneg_right hrt (mul_nonneg (by positivity) (by linarith))
      _ = B/A * (t * (X.speed (1/B) - X.speed 0)) := by ring
      _ = B/A * B := by rw [hB.2]
  have h3 : B/A * B < 1 * B := mul_lt_mul_of_pos_right ((div_lt_one hA0).2 h) hB0
  linarith

/-- The scale k times later: it exists, is larger, and its square is at most k times larger. -/
lemma later_scale {a b R t₀ : ℝ} (hs : UniformScale.{v}) (hR : PowerRatioWith.{v} a b R t₀)
    {k : ℝ} (hk : 1 ≤ k) : ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S)
      (r A : ℝ), r₀ ≤ r → IsScale X r A →
        ∃ A', IsScale X (k*r) A' ∧ A ≤ A' ∧ A' ^ 2 ≤ k * A ^ 2 := by
  obtain ⟨_,_,s₀,-,-,hs₀,hs⟩ := hs
  obtain ⟨-,-,-,-,-,hR⟩ := hR
  refine ⟨max s₀ t₀,hs₀.trans (le_max_left _ _),fun S _ X r A hr hA => ?_⟩
  have h1 := (le_max_left _ _).trans hr
  have h2 := (le_max_right _ _).trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le (hs₀.trans h1)
  have hkr : r ≤ k*r := le_mul_of_one_le_left hr0.le hk
  obtain ⟨A',hA',-⟩ := (hs S X (k*r) (h1.trans hkr)).1
  have hA0 : 0 < A := zero_lt_one.trans_le hA.1
  have hq := (hR S X r (k*r) A A' h2 hkr hA hA').2.2
  rw [mul_div_cancel_right₀ _ hr0.ne',div_le_iff₀ hA0] at hq
  refine ⟨A',hA',scale_mono X hr0 hkr hA hA',?_⟩
  calc A' ^ 2 ≤ (Real.sqrt k * A) ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hA'.1) hq 2
    _ = k * A ^ 2 := by rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hk)]

/-- **The failure test**, uniform: `Exchange.FailTest` for all diagrams at once. -/
theorem uniform_fail {a b R t₀ : ℝ} (hs : UniformScale.{v}) (hR : PowerRatioWith.{v} a b R t₀)
    (hI : UniformInside.{v}) {D τ ω l : ℝ} (hD : 1 < D) (hτ : 0 < τ) (hω : 0 < ω) (hl : 0 < l)
    (hl2 : l < 12) : ∃ p r₀ : ℝ, 0 < p ∧ p ≤ 1 ∧ 1 ≤ r₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ), r₀ ≤ r → IsScale X r A →
        ∀ (u : ℝ) (y : ℤ) (m : ℕ) (ends : Fin m → ℤ × ℤ),
          Covered (filmLaw X) (u - 6*(r/X.α)) (12*(r/X.α)) y (D*A^2) ((D-1)*A^2) (2*p*(A/X.d))
            (ω*A^2) (l*(r/X.α)) τ ends := by
  have hβ : l/12 ∈ Ioo (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  let I := Finset.range (⌊48*D⌋₊+1)
  have h1 : ∀ k : ℕ, ∃ σ t₁ : ℝ, 0 < σ ∧ 1 ≤ t₁ ∧ (1/24 < (k:ℝ)/48 →
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (t A : ℝ), t₁ ≤ t → IsScale X t A →
        ∀ (a : ℝ) (y : ℤ) (m : ℕ) (ends : Fin m → ℤ × ℤ),
          Interior.Priced (filmLaw X) a (t/X.α) y ((k:ℝ)/48*A^2) (((k:ℝ)/48-1/24)*A^2)
            (σ*(A/X.d)) (ω/12*A^2) (l/12*(t/X.α)) τ ends) := by
    intro k
    by_cases hk : 1/24 < (k:ℝ)/48
    · obtain ⟨σ,t₁,h,ht,h'⟩ := hI (k/48) (1/24) (l/12) τ (ω/12) (by norm_num) hk hβ hτ
        (by positivity)
      exact ⟨σ,t₁,h,ht,fun _ => h'⟩
    · exact ⟨1,1,one_pos,le_rfl,fun h => absurd h hk⟩
  choose σ t₁ hσ ht₁ hP using h1
  have hI0 : I.Nonempty := ⟨0,by simp [I]⟩
  obtain ⟨k₀,hk₀,hmin⟩ := I.exists_min_image σ hI0
  obtain ⟨k₁,hk₁,hmax⟩ := I.exists_max_image t₁ hI0
  obtain ⟨r₁,hr₁,hlater⟩ := later_scale hs hR (k := 12) (by norm_num)
  refine ⟨min 1 (σ k₀/2),max r₁ (t₁ k₁),lt_min one_pos (half_pos (hσ _)),min_le_left _ _,
    hr₁.trans (le_max_left _ _),fun S _ X r A hr hA u y m ends => ?_⟩
  obtain ⟨A',hA',hAA,hA2⟩ := hlater S X r A ((le_max_left _ _).trans hr) hA
  have hr0 : 0 < r := zero_lt_one.trans_le (hr₁.trans ((le_max_left _ _).trans hr))
  have hα : (0:ℝ) < X.α := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hA0 : 0 < A := zero_lt_one.trans_le hA.1
  have hA0' : 0 < A' := hA0.trans_le hAA
  have hW : 0 < A^2 := by positivity
  have hW2 : 0 < A'^2 := by positivity
  have hWW : A^2 ≤ A'^2 := pow_le_pow_left₀ hA0.le hAA 2
  obtain ⟨k,hk,hk1,hk2,hk3⟩ := mesh (s := A^2/A'^2) hD
    (by rw [le_div_iff₀ hW2]; linarith) ((div_le_one hW2).mpr hWW)
  rw [← mul_div_assoc,le_div_iff₀ hW2] at hk2
  rw [← mul_div_assoc,div_le_iff₀ hW2] at hk3
  have hb : 2*min 1 (σ k₀/2)*(A/X.d) ≤ σ k*(A'/X.d) := by
    have e1 : 2*min 1 (σ k₀/2) ≤ σ k := by linarith [min_le_right 1 (σ k₀/2),hmin k hk]
    exact mul_le_mul e1 (div_le_div_of_nonneg_right hAA hd.le) (div_pos hA0 hd).le (hσ k).le
  have ht : t₁ k ≤ 12*r := by
    have := (hmax k hk).trans ((le_max_right _ _).trans hr)
    linarith
  obtain ⟨E,hE,hfail,hloc,hbound,-⟩ := hP k hk1 S X (12*r) A' ht hA' (u-6*(r/X.α)) y m ends
  have e2 : 12*r/X.α = 12*(r/X.α) := mul_div_assoc _ _ _
  have e3 : l/12*(12*(r/X.α)) = l*(r/X.α) := by ring
  rw [e2] at hfail hloc
  rw [e3] at hfail
  refine ⟨E,hE,fun Y hY q hq => (hfail Y hY q).mpr ?_,fun q Y Z hY hZ hYZ => ?_,hbound⟩
  · refine fail_sub hk2 hk3 ?_ hb ?_ hq
    · exact mul_le_mul_of_nonneg_right (by linarith) hW2.le
    · calc ω/12*A'^2 ≤ ω/12*(12*A^2) := by gcongr
        _ = ω*A^2 := by ring
  · exact hloc q Y Z hY hZ fun t ht z hz => hYZ t ht z (window_mono hk2 hz)

/-- The law of the film is a product. -/
lemma film_prod {S : Type*} [MeasurableSpace S] (X : Diagram S) :
    filmLaw X = (X.law.map (Cell.stored X.N X.B)).prod (X.law.map (Cell.stored X.N X.B)) := by
  have hm := Cell.stored_meas X.clocks
  exact (Measure.map_prod_map _ _ hm hm).symm

/-- **The failure test with prices**, uniform: `Exchange.fail_prices` for all diagrams at once. -/
theorem uniform_prices {a b R t₀ : ℝ} (hs : UniformScale.{v}) (hR : PowerRatioWith.{v} a b R t₀)
    (hI : UniformInside.{v}) {D τ ω l : ℝ} (hD : 1 < D) (hτ : 0 < τ) (hω : 0 < ω) (hl : 0 < l)
    (hl2 : l < 12) : ∃ p r₀ : ℝ, 0 < p ∧ p ≤ 1 ∧ 1 ≤ r₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A : ℝ), r₀ ≤ r → IsScale X r A →
        ∀ (u : ℝ) (y : ℤ) (o : Ordered.Offers) (H : ℝ), 0 ≤ u - 6*(r/X.α) → u + 6*(r/X.α) ≤ H →
        ∃ (f : AxisZ → ℤ → ℤ → WithBot ℝ) (T : Set AxisZ), MeasurableSet T ∧
          (∀ Y, RegularAxis Y → FiniteSearch Y → ∀ i k, ∃ A Z : WithBot ℝ,
            Maximum (Into Y (u - 6*(r/X.α)) i) (Faces (arrive o) free) A ∧
            Maximum (OutOf Y H (u + 6*(r/X.α)) k) (Faces free free) Z ∧ f Y i k = A + Z) ∧
          (∀ Y, RegularAxis Y → PriceFail (u - 6*(r/X.α)) (12*(r/X.α)) y (D*A^2) ((D-1)*A^2)
            (2*p*(A/X.d)) (ω*A^2) (l*(r/X.α)) (pairPrice (f Y)) Y → Y ∈ T) ∧
          ∀ g : AxisZ → ℝ≥0∞, Measurable g →
            Blind (filmLaw X) (u - 6*(r/X.α)) (u + 6*(r/X.α)) (siteWindow y (D*A^2)) g →
            ∫⁻ Y, g Y * T.indicator 1 Y ∂filmLaw X ≤
              ENNReal.ofReal τ * ∫⁻ Y, g Y ∂filmLaw X := by
  obtain ⟨p,r₀,hp,hp1,hr₀,hF⟩ := uniform_fail hs hR hI hD hτ hω hl hl2
  refine ⟨p,r₀,hp,hp1,hr₀,fun S _ X r A hr hA u y o H h0 h1 => ?_⟩
  have := X.prob
  have hs0 : 0 ≤ r/X.α := div_nonneg (zero_le_one.trans (hr₀.trans hr)) X.pos.le
  obtain ⟨f,hf,hfo,hfm⟩ := priceSupply o H (u-6*(r/X.α)) (u+6*(r/X.α)) h0 (by linarith) h1
  have e : u-6*(r/X.α)+12*(r/X.α) = u+6*(r/X.α) := by ring
  have hc := hF S X r A hr hA u y
  rw [film_prod X] at hc ⊢
  obtain ⟨T,hT,hT1,hT2⟩ := fail_given X.clocks (by linarith : 0 ≤ 12*(r/X.α)) f (fun i _ k _ =>
    ⟨fun c => hf c i k,fun Y Z hY hZ he => congrFun (congrFun
      (hfo.of_univ Y Z hY hZ (by rwa [e] at he)) i) k⟩) hc
  rw [e] at hT2
  exact ⟨f,T,hT,hfm,hT1,hT2⟩

end TetrominoDeposition.Mix.Many
