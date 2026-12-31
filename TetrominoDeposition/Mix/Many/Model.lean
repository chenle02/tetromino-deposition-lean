/-
Le Chen. Proof of L:mix-many, third part: the exceptional set of nested
failures, with constants common to all fractions. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Many.Count
import TetrominoDeposition.Exchange.OptionsModelCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix.Many

open Ages (Diagram)
open Cell (AxisZ)
open Exchange
open Shells
open Shells.Variables (radius indices)

universe v

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The cylinder of the mesh point a at the dyadic radius of index j: half-time 6r and radius
D A_r². -/
def tubes (A : ℝ → ℝ) (D : ℝ) : Boxes (ℤ × ℤ) where
  lo j a := gridTime (radius j/X.α) a - 6*(radius j/X.α)
  hi j a := gridTime (radius j/X.α) a + 6*(radius j/X.α)
  sites j a := siteWindow (meshPlace (A (radius j)^2) a) (D*A (radius j)^2)

/-- The radii of B have centres with nested tests at the field Y: see `Exchange.Chain`. -/
def Nest (A : ℝ → ℝ) (D : ℝ) (d : ℕ) (centres : ℕ → Finset (ℤ × ℤ)) (I T : ℕ → ℤ × ℤ → Set AxisZ)
    (B : Finset ℕ) (Y : AxisZ) : Prop :=
  Chain (filmLaw X) (tubes X A D) d centres I T B Y

lemma wide_six {a b R t₀ : ℝ} (hR : PowerRatioWith.{v} a b R t₀) {S : Type v} [MeasurableSpace S]
    {X : Diagram S} {A : ℝ → ℝ} (hA : ScaleFrom X t₀ A) {r : ℝ} (hr : t₀ ≤ r) :
    A (6*r)^2 ≤ 6*A r^2 := by
  obtain ⟨-,-,-,-,ht,hR⟩ := hR
  have hr0 : 0 < r := zero_lt_one.trans_le (ht.trans hr)
  have h6 : r ≤ 6*r := by linarith
  have h1 := hA r hr
  have h2 := hA (6*r) (hr.trans h6)
  have hA0 : 0 < A r := zero_lt_one.trans_le h1.1
  have hq := (hR S X r (6*r) _ _ hr h6 h1 h2).2.2
  rw [mul_div_cancel_right₀ _ hr0.ne',div_le_iff₀ hA0] at hq
  calc A (6*r)^2 ≤ (Real.sqrt 6 * A r)^2 := pow_le_pow_left₀ (zero_le_one.trans h2.1) hq 2
    _ = 6*A r^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num)]

/-- From some n on every radius of the index interval is at least r₀. -/
lemma radii_from {δ e : ℝ} (hδ : 0 < δ) (r₀ : ℝ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ j ∈ indices δ e n, r₀ ≤ radius j :=
  eventually_atTop.mp (ModelCount.radii_eventually hδ (eventually_ge_atTop r₀))

/-- **The exceptional set of nested failures**, uniform: `Exchange.ModelCountSupply` for all
diagrams at once. The tests G depend on C alone. The tolerance p comes after ε and ω, the power κ
and the first n after the distance d of the radii. -/
theorem uniform_model {a₀ b₀ R t₀ : ℝ} (hs : UniformScale.{v})
    (hR : PowerRatioWith.{v} a₀ b₀ R t₀) (hin : UniformInside.{v})
    (hcount : UniformMeetingCount.{v}) {C D δ e : ℝ} (hC : 10 ≤ C) (hD : 24 ≤ D) (hδ : 0 < δ)
    (hδe : δ < e) :
    ∃ (G : ∀ (S : Type v) [MeasurableSpace S], Diagram S → ℝ → Count.Centre → Set AxisZ) (r₁ : ℝ),
      (∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
        ∀ r, r₁ ≤ r → Count.Tests (filmLaw X) (6*(r/X.α)) (A (6*r)^2) (1/10) (G S X r)) ∧
      ∀ ε ω : ℝ, 0 < ε → 0 < ω → ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ d : ℕ, 0 < d →
        ∃ (κ K : ℝ) (n₀ : ℕ), 0 < κ ∧ 0 < K ∧
          ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
          ∀ n : ℕ, n₀ ≤ n → ∀ (H : ℝ) (l : Ordered.Offers) (centres : ℕ → Finset (ℤ × ℤ)),
            (∀ᵐ w ∂X.law.prod X.law, Count.Reached H (film X w) (rewards l)) →
            (∀ j ∈ indices δ e n, ∀ a ∈ centres j, Count.Room H (6*(radius j/X.α))
              (countAt (radius j/X.α) (A (radius j)^2) a)) →
            ∃ I T : ℕ → ℤ × ℤ → Set AxisZ,
              (∀ j a, MeasurableSet (I j a) ∧ MeasurableSet (T j a)) ∧
              (∀ j ∈ indices δ e n, ∀ a ∈ centres j, let r := radius j; let s := r/X.α
                (∀ Y, RegularAxis Y → (Y ∈ I j a ↔ Y ∈ G S X r (countAt s (A r^2) a) ∧
                  Count.Evidence (rawSpeed X) H (6*s) (A (6*r)/X.d) (A (6*r)^2) C
                    (countAt s (A r^2) a) Y (rewards l))) ∧
                ∀ Y, RegularAxis Y → FiniteSearch Y → ∀ i : Bool, ∃ g : ℤ → ℤ → WithBot ℝ,
                  PricesAt H (gridTime s a - 6*s) (12*s) Y (rewards l) i g ∧
                  (PriceFail (gridTime s a - 6*s) (12*s) (meshPlace (A r^2) a) (D*A r^2)
                    ((D-1)*A r^2) (2*p*(A r/X.d)) (ω*A r^2) (1/100*s) (pairPrice g) Y →
                      Y ∈ T j a)) ∧
              filmLaw X {Y | ∃ B ⊆ indices δ e n, ε * ((indices δ e n).card : ℝ) < (B.card : ℝ) ∧
                Nest X A D d centres I T B Y} ≤ ENNReal.ofReal (K * (n:ℝ)^(-κ)) := by
  classical
  obtain ⟨G,K,r₂,hK,hr₂,hcount⟩ := uniform_count hcount hC
  have ht₀ : 1 ≤ t₀ := hR.2.2.2.2.1
  have six : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
      ∀ r, max t₀ r₂ ≤ r → 0 < A r ∧ IsScale X (6*r) (A (6*r)) ∧ A (6*r)^2 ≤ 6*A r^2 := by
    intro S _ X A hA r hr
    have h1 := (le_max_left _ _).trans hr
    exact ⟨zero_lt_one.trans_le (hA r h1).1,hA _ (by linarith),wide_six hR hA h1⟩
  refine ⟨G,max t₀ r₂,fun S _ X A hA r hr => ?_,fun ε ω hε hω => ?_⟩
  · obtain ⟨h1,h2,h3⟩ := six S X A hA r hr
    exact (hcount S X r _ _ ((le_max_right _ _).trans hr) h1 h2 h3).1
  obtain ⟨q,hq,-,hpow⟩ := nestedPower ε hε
  have hK' : ENNReal.ofReal K.toReal = K := ENNReal.ofReal_toReal hK.ne
  have hK0 : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  let τ := q^2/(4*(K.toReal+1))
  have hτ : 0 < τ := by positivity
  have hτK : 4*(τ*K.toReal) ≤ q^2 := by
    have h₁ : 4*(τ*(K.toReal+1)) = q^2 := by
      simp only [τ]
      field_simp
    nlinarith
  obtain ⟨p,r₃,hp,hp1,hr₃,hfail⟩ := uniform_prices hs hR hin (D := D) (τ := τ/2) (ω := ω)
    (l := 1/100) (by linarith) (by positivity) hω (by norm_num) (by norm_num)
  refine ⟨p,hp,hp1,fun d hd => ?_⟩
  obtain ⟨M,κ,hM,hκ,hbound⟩ := hpow (2*(1+K.toReal)) d δ e (by positivity) hd hδ.le hδe
  obtain ⟨n₀,hn₀⟩ := radii_from (e := e) hδ (max (max t₀ r₂) r₃)
  refine ⟨κ,M,max n₀ 1,hκ,hM,fun S _ X A hA n hn H l centres hreach hroom => ?_⟩
  have hn₄ : 1 ≤ n := (le_max_right _ _).trans hn
  have hn₃ := hn₀ n ((le_max_left _ _).trans hn)
  have := X.prob
  have := film_prob X
  have hα : (0:ℝ) < X.α := X.pos
  let μ := filmLaw X
  let b := tubes X A D
  let s : ℕ → ℝ := fun j => radius j/X.α
  let w : ℕ → ℝ := fun j => A (radius j)^2
  let w₆ : ℕ → ℝ := fun j => A (6*radius j)^2
  have hs0 (j : ℕ) : 0 < s j := div_pos (ModelCount.radius_pos j) hα
  have big {j : ℕ} (hj : j ∈ indices δ e n) := six S X A hA _ ((le_max_left _ _).trans (hn₃ j hj))
  have hw0 {j : ℕ} (hj : j ∈ indices δ e n) : 0 < w j := pow_pos (big hj).1 2
  -- the two events of each centre
  have hI : ∀ j, ∃ E : Count.Centre → Set AxisZ, j ∈ indices δ e n →
      (∀ z, MeasurableSet (E z) ∧ ∀ Y, RegularAxis Y → (Y ∈ E z ↔ Count.Evidence (rawSpeed X) H
        (6*s j) (A (6*radius j)/X.d) (w₆ j) C z Y (rewards l))) ∧
      ∀ (T : Finset (ℤ × ℤ)) (lo hi : ℝ) (F : Set ℤ) (g : AxisZ → ℝ≥0∞),
        (∀ a ∈ T, Count.Room H (6*s j) (countAt (s j) (w j) a)) →
        (∀ a ∈ T, ∀ t i, Count.InBox (6*s j) (w₆ j) (countAt (s j) (w j) a) t i →
          t ∈ Icc lo hi ∧ i ∈ F) →
        Measurable g → OffBox lo hi F g →
        ∫⁻ Y, g Y * (∑ a ∈ T, (E (countAt (s j) (w j) a) ∩
          G S X (radius j) (countAt (s j) (w j) a)).indicator (fun _ => (1:ℝ≥0∞)) Y) ^ 2 ∂μ ≤
            K * ∫⁻ Y, g Y ∂μ := by
    intro j
    by_cases hj : j ∈ indices δ e n
    · obtain ⟨h1,h2,h3⟩ := big hj
      obtain ⟨E,hE⟩ := (hcount S X (radius j) _ _ ((le_max_right _ _).trans
        ((le_max_left _ _).trans (hn₃ j hj))) h1 h2 h3).2 H (rewards l) hreach
      exact ⟨E,fun _ => hE⟩
    · exact ⟨fun _ => ∅,fun k => absurd k hj⟩
  choose E hE using hI
  have hG {j : ℕ} (hj : j ∈ indices δ e n) : Count.Tests μ (6*s j) (w₆ j) (1/10)
      (G S X (radius j)) := by
    obtain ⟨h1,h2,h3⟩ := big hj
    exact (hcount S X (radius j) _ _ ((le_max_right _ _).trans
      ((le_max_left _ _).trans (hn₃ j hj))) h1 h2 h3).1
  have hT : ∀ j a, ∃ T : Set AxisZ, MeasurableSet T ∧
      (j ∈ indices δ e n → a ∈ centres j →
        (∀ Y, RegularAxis Y → FiniteSearch Y → ∀ i : Bool, ∃ g : ℤ → ℤ → WithBot ℝ,
          PricesAt H (gridTime (s j) a - 6*s j) (12*s j) Y (rewards l) i g ∧
          (PriceFail (gridTime (s j) a - 6*s j) (12*s j) (meshPlace (w j) a) (D*w j) ((D-1)*w j)
            (2*p*(A (radius j)/X.d)) (ω*w j) (1/100*s j) (pairPrice g) Y → Y ∈ T)) ∧
        ∀ g : AxisZ → ℝ≥0∞, Measurable g → b.Out μ j a g →
          ∫⁻ Y, g Y * T.indicator 1 Y ∂μ ≤ ENNReal.ofReal τ * ∫⁻ Y, g Y ∂μ) := by
    intro j a
    by_cases hj : j ∈ indices δ e n ∧ a ∈ centres j
    swap
    · exact ⟨∅,MeasurableSet.empty,fun k₁ k₂ => absurd ⟨k₁,k₂⟩ hj⟩
    have hr := hs0 j
    have hm := hroom j hj.1 a hj.2
    have hlow := hm.low
    have hhigh := hm.high
    simp only [countAt] at hlow hhigh
    change 0 ≤ gridTime (s j) a - 3*s j - 8*(6*s j) at hlow
    change gridTime (s j) a - 3*s j + 8*(6*s j) ≤ H at hhigh
    have key := fun i : Bool => hfail S X (radius j) (A (radius j))
      ((le_max_right _ _).trans (hn₃ j hj.1))
      (hA _ ((le_max_left _ _).trans ((le_max_left _ _).trans (hn₃ j hj.1))))
      (gridTime (s j) a) (meshPlace (w j) a) (if i then l else single l) H
      (by change 0 ≤ gridTime (s j) a - 6*s j; linarith)
      (by change gridTime (s j) a + 6*s j ≤ H; linarith)
    choose f T hT h₁ h₂ h₃ using key
    refine ⟨T true ∪ T false,(hT true).union (hT false),fun _ _ => ⟨fun Y hY hf i => ?_,?_⟩⟩
    · refine ⟨f i Y,fun x y => ?_,fun k => ?_⟩
      · obtain ⟨A',Z,k₁,k₂,k₃⟩ := h₁ i Y hY hf x y
        refine ⟨A',Z,k₁,?_,k₃⟩
        rw [show gridTime (s j) a - 6*s j + 12*s j = gridTime (s j) a + 6*s j by ring]
        exact k₂
      · have k' := h₂ i Y hY k
        cases i
        exacts [.inr k',.inl k']
    · intro g hg hb
      exact ModelCount.union_bound hτ.le hg (hT true) (h₃ true g hg hb) (h₃ false g hg hb)
  choose T mT hT using hT
  let I : ℕ → ℤ × ℤ → Set AxisZ := fun j a => if j ∈ indices δ e n then
    E j (countAt (s j) (w j) a) ∩ G S X (radius j) (countAt (s j) (w j) a) else ∅
  have hIj {j : ℕ} (hj : j ∈ indices δ e n) (a : ℤ × ℤ) : I j a =
      E j (countAt (s j) (w j) a) ∩ G S X (radius j) (countAt (s j) (w j) a) := ite_eq_left hj
  have mI j a : MeasurableSet (I j a) := by
    by_cases hj : j ∈ indices δ e n
    · rw [hIj hj]
      exact ((hE j hj).1 _).1.inter (hG hj _).1
    · rw [show I j a = ∅ from ite_eq_right hj]
      exact MeasurableSet.empty
  have hl j a : b.lo j a ≤ b.hi j a := by
    have := hs0 j
    change gridTime (s j) a - 6*s j ≤ gridTime (s j) a + 6*s j
    linarith
  refine ⟨I,T,fun j a => ⟨mI j a,mT j a⟩,
    fun j hj a ha => ⟨fun Y hY => ?_,(hT j a hj ha).1⟩,?_⟩
  · rw [hIj hj,mem_inter_iff,((hE j hj).1 _).2 Y hY,and_comm]
  -- the first moment
  have first : ∀ j ∈ indices δ e n, ∑ a ∈ centres j, μ (I j a) ≤
      ENNReal.ofReal (2*(1+K.toReal)/2) := by
    intro j hj
    have hr := hs0 j
    have k := (hE j hj).2 (centres j) 0 H univ (fun _ => 1) (hroom j hj) (fun a ha t i ht => by
      have h₁ := (hroom j hj a ha).low
      have h₂ := (hroom j hj a ha).high
      change 0 ≤ (countAt (s j) (w j) a).1 - 8*(6*s j) at h₁
      change (countAt (s j) (w j) a).1 + 8*(6*s j) ≤ H at h₂
      exact ⟨⟨by linarith [ht.1.1],by linarith [ht.1.2]⟩,mem_univ i⟩) measurable_const
      fun _ _ _ _ _ => rfl
    simp only [one_mul,lintegral_const,measure_univ,mul_one,← hIj hj] at k
    have mi a : Measurable ((I j a).indicator fun _ => (1:ℝ≥0∞)) :=
      measurable_const.indicator (mI j a)
    calc _ = ∫⁻ Y, ∑ a ∈ centres j, (I j a).indicator (fun _ => (1:ℝ≥0∞)) Y ∂μ := by
          rw [lintegral_finsetSum _ fun a _ => mi a]
          exact Finset.sum_congr rfl fun a _ => (lintegral_indicator_one (mI j a)).symm
      _ ≤ ∫⁻ Y, 1 + (∑ a ∈ centres j, (I j a).indicator (fun _ => (1:ℝ≥0∞)) Y) ^ 2 ∂μ :=
          lintegral_mono fun Y => ModelCount.le_one_add_sq _
      _ ≤ 1 + K := by
          rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
          exact add_le_add le_rfl k
      _ = _ := by
          rw [mul_div_cancel_left₀ _ two_ne_zero,ENNReal.ofReal_add zero_le_one hK0,hK',
            ENNReal.ofReal_one]
  -- the second moment
  have second : ∀ j ∈ indices δ e n, ∀ j' ∈ indices δ e n, j' + d ≤ j → ∀ a ∈ centres j,
      ∀ g, Measurable g → b.Out μ j a g →
        ∫⁻ Y, g Y * (∑ a' ∈ (centres j').filter fun a' => b.In j' a' j a,
          (I j' a').indicator 1 Y) ^ 2 ∂μ ≤ ENNReal.ofReal K.toReal * ∫⁻ Y, g Y ∂μ := by
    intro j hj j' hj' hjj a _ g hg hb
    have hr := hs0 j'
    have hrr : s j' ≤ s j :=
      div_le_div_of_nonneg_right (ModelCount.radius_mono (by omega)) hα.le
    have hW : 0 < w j' := hw0 hj'
    have hW6 : w₆ j' ≤ 6*w j' := (big hj').2.2
    let g' := average μ (b.lo j a) (b.hi j a) (b.sites j a) g
    have he : g' =ᵐ[μ] g := blind_average hb
    have hoff : OffBox (b.lo j a + 3*s j') (b.hi j a - 3*s j') (b.sites j a) g' := by
      refine average_off μ (by linarith) ?_ (by linarith) Subset.rfl g
      change gridTime (s j) a - 6*s j + 3*s j' ≤ gridTime (s j) a + 6*s j - 3*s j'
      linarith
    have k := (hE j' hj').2 ((centres j').filter fun a' => b.In j' a' j a) _ _ _ g'
      (fun a' ha' => hroom j' hj' a' (Finset.mem_filter.mp ha').1) (fun a' ha' t i ht => by
        obtain ⟨k₁,k₂,k₃⟩ := (Finset.mem_filter.mp ha').2
        change b.lo j a ≤ gridTime (s j') a' - 6*s j' at k₁
        change gridTime (s j') a' + 6*s j' ≤ b.hi j a at k₂
        obtain ⟨⟨t₁,t₂⟩,hi⟩ := ht
        change gridTime (s j') a' - 3*s j' ≤ t at t₁
        change t ≤ gridTime (s j') a' - 3*s j' + 6*s j' at t₂
        refine ⟨⟨by linarith,by linarith⟩,k₃ ?_⟩
        change |(i:ℝ) - meshPlace (w j') a'| ≤ 4*w₆ j' at hi
        change |(i:ℝ) - meshPlace (w j') a'| ≤ D*w j'
        nlinarith) (average_meas hg) hoff
    simp only [← hIj hj'] at k
    rw [hK']
    calc _ = ∫⁻ Y, g' Y * (∑ a' ∈ (centres j').filter fun a' => b.In j' a' j a,
            (I j' a').indicator (fun _ => (1:ℝ≥0∞)) Y) ^ 2 ∂μ :=
          lintegral_congr_ae (he.mono fun Y hY => by simp only [hY]; rfl)
      _ ≤ K * ∫⁻ Y, g' Y ∂μ := k
      _ = _ := by rw [lintegral_congr_ae he]
  have nested : Nested μ (indices δ e n) d (2*(1+K.toReal)) q centres (b.first μ I)
      (b.child μ I T) (b.Out μ) := by
    have h := nestedModelSupply X.α S X.law X.N X.B X.clocks (ℤ × ℤ) b (indices δ e n) d centres
      I T (2*(1+K.toReal)) τ K.toReal q hl mI mT (by positivity) hτ.le hK0 hq hτK
    rw [← film_prod X] at h
    exact h first (fun j hj a ha => (hT j a hj ha).2) second
  refine (measure_mono ?_).trans (hbound n hn₄ AxisZ (ℤ × ℤ) μ centres _ _ _ nested)
  rintro Y ⟨B,hB,hc,a,ha⟩
  refine ⟨B,hB,hc,a,fun j hj => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := ha j hj
  refine ⟨h₁,?_,fun j' hj' hd' => ?_⟩
  · rw [Boxes.first,indicator_of_mem h₂]
    exact le_rfl
  · obtain ⟨k₁,k₂⟩ := h₃ j' hj' hd'
    rw [Boxes.child,ite_eq_left k₁,indicator_of_mem k₂]
    exact le_rfl

end TetrominoDeposition.Mix.Many
