/-
Le Chen. A failed test at a near site. The box of the test lies below the
cut, so a redraw keeps the change of colour and the paths down to the cut, and the site stays
near at a larger allowance. The sum over the sites is the expected number of near winners.
Book, Chapter 19, L:mix-pair with E:mix-22.
-/
module

public import TetrominoDeposition.Mix.SiteField
public import TetrominoDeposition.Mix.FailedAssembly
public import TetrominoDeposition.Mix.TestsCost
public import TetrominoDeposition.Mix.SiteCountClosure

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

universe v

/-- A near site at a cut above the box stays near. -/
lemma BoxPair.near {d : ℝ} {n n' : Counts} {w w' : Noise} {A a b r T : Time} {x₀ : ℤ}
    {W K G h p : ℝ} {m : ℕ} (P : BoxPair d n n' w w' A a b x₀ W K G) (hG : 0 ≤ G) (hr : b ≤ r)
    (hT : r ≤ T) {i : ℤ} (hi : pathNear d n w T r m p h i) :
    pathNear d n' w' T r m p (h + 2*(2*K + G)) i := by
  have h0 := P.top_near hG (hr.trans hT) 0
  have h1 := P.top_near hG (hr.trans hT) m
  have h2 := P.rest_near hG hr i
  have hj : pathJoint d n' w' T r m p i = pathJoint d n w T r m p i := by
    unfold pathJoint
    rw [P.above hr hT, P.above hr hT]
  obtain ⟨v,ev,hv⟩ := near_value hi
  have h3 : max (pathRest d n' w' T 0) (p + pathRest d n' w' T m) ≤
      max (pathRest d n w T 0) (p + pathRest d n w T m) + (2*K + G) :=
    max_le (h0.trans (add_le_add (le_max_left _ _) le_rfl))
      (by linarith [le_max_right (pathRest d n w T 0) (p + pathRest d n w T m)])
  unfold pathNear
  rw [hj, ev, ← WithBot.coe_add]
  exact WithBot.coe_le_coe.2 (by linarith [(abs_le.1 h2).1])

lemma pathNear_mono {d : ℝ} {n : Counts} {w : Noise} {T r : Time} {m : ℕ} {p h h' : ℝ} {i : ℤ}
    (hh : h ≤ h') (H : pathNear d n w T r m p h i) : pathNear d n w T r m p h' i :=
  le_trans (WithBot.coe_le_coe.2 (by linarith)) H

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T r : Time} {m : ℕ}

/-- The expected number of near winners is the sum over the sites. -/
lemma countCut_sum (hr : r ≤ T) (hm : 1 ≤ m) (a : ℤ) (h : ℝ) :
    ∑' i : ℤ, X.law {ω | clocksOf X.N X.B ω ∈ nearField X T r m a h i} =
      countCut X T m a h r := by
  classical
  have mc := Cell.clocks_meas X.clocks
  have e : ∀ i : ℤ, X.law {ω | clocksOf X.N X.B ω ∈ nearField X T r m a h i} =
      ∫⁻ ω, (nearField X T r m a h i).indicator (1 : ClockField → ℝ≥0∞) (clocksOf X.N X.B ω)
        ∂X.law := fun i => (lintegral_event mc (nearField_meas X T r m a h i)).symm
  rw [tsum_congr e, ← lintegral_tsum (f := fun (i : ℤ) ω =>
    (nearField X T r m a h i).indicator (1 : ClockField → ℝ≥0∞) (clocksOf X.N X.B ω)) fun i =>
    ((measurable_one.indicator (nearField_meas X T r m a h i)).comp mc).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Cell.search_event X.clocks.1] with ω hω
  have hrt := phys_mono X hr
  have iff : ∀ i, clocksOf X.N X.B ω ∈ nearField X T r m a h i ↔ ω ∈ touches X T r m a h ∧
      i ∈ {i : ℤ | ((Cell.IncrementSupply.best (X.N ω) (Cell.marks (X.B ω)) (X.physical T) m a -
        h / X.d : ℝ) : WithBot ℝ) ≤ Cell.IncrementSupply.total (X.N ω) (Cell.marks (X.B ω))
          (X.physical T) (X.physical r) m a i} := fun i =>
    (counted_field hω.1 hrt (X.B ω) m (by exact_mod_cast hm) a i _).symm
  by_cases ht : ω ∈ touches X T r m a h
  · rw [indicator_of_mem ht]
    have fin := near_finite hω.1 hrt (Cell.marks (X.B ω)) m a (h / X.d)
    change _ = ((Set.ncard _ : ℕ) : ℝ≥0∞)
    rw [← ENat.toENNReal_coe, fin.cast_ncard_eq, ← ENNReal.tsum_set_one,
      tsum_subtype _ fun _ => (1:ℝ≥0∞)]
    refine tsum_congr fun i => ?_
    simp only [indicator, iff i, ht, true_and, Pi.one_apply]
  · rw [indicator_of_notMem ht]
    refine (tsum_congr fun i => ?_).trans tsum_zero
    exact indicator_of_notMem (fun k => ht ((iff i).1 k).1) _

variable {om C c Dl : ℝ}

/-- One near site i and one test at the site i + x. -/
lemma one_site (hc : 0 < c) (hom : om < 1) (body : LevelBody.{v} om C c Dl)
    (hr : r ≤ T) (hm : 1 ≤ m) (a : ℤ) (h : ℝ) (x : ℤ) (u : Time) (L : ℕ) {q : ℝ} (hq : 0 ≤ q)
    {F : (i : ℤ) → Set (closeSites i ((2 ^ L : Time) : ℝ) → Time → ℕ × ℝ)}
    (hF : ∀ i, MeasurableSet (F i)) (hFq : ∀ i, X.law.real (boxFails X (2 ^ L) (r - u) F i) ≤ q)
    (i : ℤ) :
    X.law ({ω | clocksOf X.N X.B ω ∈ nearField X T r m a h i} ∩
        boxFails X (2 ^ L) (r - u) F (i + x)) ≤
      ∑' J, 2 * (levelPrice om C c q L J * X.law {ω | clocksOf X.N X.B ω ∈
        nearField X T r m a (h + Dl * (levelRad L J : Time)) i}) := by
  have hb : r - u ≤ r := tsub_le_self
  obtain ⟨Φ,D,h0,hΦ,hD',price,half,pair⟩ := body S X (i + x) (r - u) L
    (boxTest X (closeSites (i + x) ((2 ^ L : Time) : ℝ)) (r - u - 2 ^ L) (r - u) (F (i + x)))
    (boxTest_local X (hF (i + x)))
  have loc := boxFails_local X (2 ^ L) (r - u)
  have hp : ∀ J, X.law {ω | clocksOf X.N X.B ω ∈ Φ J} ≤ levelPrice om C c q L J := by
    rintro (_ | J)
    · refine (measure_mono_ae ?_).trans
        ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq).2 (hFq (i + x)))
      filter_upwards [loc] with ω hω hx
      change clocksOf X.N X.B ω ∈ Φ 0 at hx
      rw [h0] at hx
      exact (hω _ F).1 hx
    · exact price J
  have hs : ∑' J, X.law {ω | clocksOf X.N X.B ω ∈ Φ J} ≠ ⊤ :=
    ne_top_of_le_ne_top (levelPrice_sum hc hom q L) (tsum_le_tsum hp)
  have key := failed_levels X.clocks (fun J => slabSites (i + x) (levelRad L J : Time))
    (fun J => X.physical (r - u - levelRad L J : Time)) (r := X.physical (r - u : Time))
    (fun J => phys_mono X tsub_le_self) (Φ := Φ) (D := D)
    (E₁ := fun _ => nearField X T r m a h i)
    (E := fun J => nearField X T r m a (h + Dl * (levelRad L J : Time)) i)
    (G := {ω | clocksOf X.N X.B ω ∈ nearField X T r m a h i})
    hΦ hD' (fun _ => nearField_meas X _ _ _ _ _ _) (fun _ => nearField_meas X _ _ _ _ _ _) hs half
    (fun J => ae_of_all _ fun ω hG _ => hG)
    (fun J => by
      filter_upwards [pair J, Measure.quasiMeasurePreserving_fst.ae (near_reads X),
        redraw_near_reads X (tsub_le_self : r - u - levelRad L J ≤ r - u)
          (slabSites (i + x) (levelRad L J : Time))] with w hw read read' hE pass hn
      obtain ⟨A,K,G,hG,hKG,P⟩ := (hw pass).2 hn
      obtain ⟨hcon,hi⟩ := (read T r hr m hm a h i).1 hE
      refine (read' T r hr m hm a _ i).2 ⟨?_,?_⟩
      · exact contact_mono (by linarith) (P.contact hG hb hr hcon)
      · exact pathNear_mono (by linarith) (P.near hG hb hr hi))
  refine (measure_mono_ae ?_).trans (key.trans
    (tsum_le_tsum fun J => mul_le_mul_right (mul_le_mul_left (hp J) _) _))
  filter_upwards [loc] with ω hω hG
  refine ⟨hG.1,?_⟩
  change clocksOf X.N X.B ω ∈ Φ 0
  rw [h0]
  exact (hω _ F).2 hG.2

/-- **One test at all near sites.** -/
theorem site_loss (hC : 1 ≤ C) (hc : 0 < c) (hom : om < 1) (body : LevelBody.{v} om C c Dl)
    (hr : r ≤ T) (hm : 1 ≤ m) (a : ℤ) (h : ℝ) (x : ℤ) (u : Time) (L : ℕ) {q : ℝ}
    (hq : 0 ≤ q) {F : (i : ℤ) → Set (closeSites i ((2 ^ L : Time) : ℝ) → Time → ℕ × ℝ)}
    (hF : ∀ i, MeasurableSet (F i))
    (hFq : ∀ i, X.law.real (boxFails X (2 ^ L) (r - u) F i) ≤ q) :
    ∑' i : ℤ, X.law ({ω | clocksOf X.N X.B ω ∈ nearField X T r m a h i} ∩
        boxFails X (2 ^ L) (r - u) F (i + x)) ≤
      ENNReal.ofReal (2 * C * q) * countCut X T m a (h + Dl * 2 ^ L) r +
      ENNReal.ofReal (2 * C) * ∑' l : ℕ, if L < l then
        ENNReal.ofReal (Real.exp (-(c * (2:ℝ) ^ ((l:ℝ) * (1 - om))))) *
          countCut X T m a (h + Dl * 2 ^ l) r else 0 := by
  let t : ℕ → ℝ≥0∞ := fun l => countCut X T m a (h + Dl * 2 ^ l) r
  let g : ℕ → ℝ≥0∞ := fun l => if L < l then
    ENNReal.ofReal (Real.exp (-(c * (2:ℝ) ^ ((l:ℝ) * (1 - om))))) * t l else 0
  have two : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  calc _ ≤ ∑' i : ℤ, ∑' J, 2 * (levelPrice om C c q L J * X.law {ω | clocksOf X.N X.B ω ∈
          nearField X T r m a (h + Dl * (levelRad L J : Time)) i}) :=
        tsum_le_tsum fun i => one_site X hc hom body hr hm a h x u L hq hF hFq i
    _ = ∑' J, 2 * (levelPrice om C c q L J * t (L + 9 * J)) := by
        rw [tsum_comm]
        refine tsum_congr fun J => ?_
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, countCut_sum X hr hm a _, levelRad_coe]
    _ = 2 * (ENNReal.ofReal q * t L) +
          ∑' J, ENNReal.ofReal (2 * C) * g (L + 9 * (J+1)) := by
        rw [tsum_eq_zero_add' CompleteLattice.summable]
        refine congrArg₂ _ rfl (tsum_congr fun J => ?_)
        have hl : L < L + 9 * (J+1) := by omega
        simp only [g, ite_eq_left hl, levelPrice]
        rw [ENNReal.ofReal_mul (by linarith : 0 ≤ C), ENNReal.ofReal_mul zero_le_two, ← two]
        ring
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · rw [← mul_assoc, two, ← ENNReal.ofReal_mul zero_le_two]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          nlinarith
        · rw [ENNReal.tsum_mul_left]
          exact mul_le_mul_right (tsum_comp_le_tsum_of_injective (level_injective L) g) _

/-- A family of local tests below the age r, with the numbers of `FailedTests`: when no test fails
at the site i, Q holds there. -/
def BoxTests (X : Diagram S) (om h : ℝ) (r : Time) (ρ K c₀ : ℝ) (n : ℕ)
    (Q : ℤ → S → Prop) : Prop :=
  ∃ (ι : Type) (I : ℕ → Finset ι) (x : ι → ℤ) (v : ι → Time)
    (F : (L : ℕ) → ι → (i : ℤ) → Set (closeSites i ((2 ^ L : Time) : ℝ) → Time → ℕ × ℝ)),
    (∀ L, ∀ j ∈ I L, ρ * h ≤ 2 ^ L ∧ v j ≤ r) ∧
    (∀ L, ((I L).card : ℝ) ≤ K * (2 ^ L) ^ n) ∧
    (∀ L j i, MeasurableSet (F L j i)) ∧
    (∀ L, ∀ j ∈ I L, ∀ i, X.law.real (boxFails X (2 ^ L) (r - v j) (F L j) i) ≤
      K * Real.exp (-c₀ * (2:ℝ) ^ ((L:ℝ) * (1 - om)))) ∧
    ∀ᵐ ω ∂X.law, ∀ k : ℤ,
      (∀ L, ∀ j ∈ I L, ω ∉ boxFails X (2 ^ L) (r - v j) (F L j) (k + x j)) → Q k ω

/-- The cost of the failed tests at one cut. -/
def lateLoss (T r : ℝ) (m : ℕ) (a : ℤ) (om h A D c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2 ^ l then
    ENNReal.ofReal (Real.exp (-c * (2:ℝ) ^ ((l:ℝ) * (1 - om)))) *
      countCut X T m a (D * 2 ^ l) r else 0)

lemma countCut_mono (hr : r ≤ T) (hm : 1 ≤ m) (a : ℤ) : Monotone fun h => countCut X T m a h r := by
  intro h h' hh
  change countCut X T m a h r ≤ countCut X T m a h' r
  rw [← countCut_sum X hr hm, ← countCut_sum X hr hm]
  refine tsum_le_tsum fun i => measure_mono_ae ?_
  filter_upwards [near_reads X] with ω hω hi
  obtain ⟨k1,k2⟩ := (hω T r hr m hm a h i).1 hi
  exact (hω T r hr m hm a h' i).2 ⟨contact_mono hh k1,pathNear_mono hh k2⟩

lemma lateLoss_mono (hr : r ≤ T) (hm : 1 ≤ m) (a : ℤ) (om h : ℝ) {A A' D D' c c' : ℝ}
    (hA : A ≤ A') (hD : D ≤ D') (hc : c' ≤ c) :
    lateLoss X T r m a om h A D c ≤ lateLoss X T r m a om h A' D' c' := by
  unfold lateLoss
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal hA) (tsum_le_tsum fun l => ?_)
  have hl : D * 2 ^ l ≤ D' * 2 ^ l := mul_le_mul_of_nonneg_right hD (by positivity)
  by_cases h1 : h ≤ D * 2 ^ l
  · rw [ite_eq_left h1, ite_eq_left (h1.trans hl)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      (countCut_mono X hr hm a hl)
    have : (0:ℝ) ≤ (2:ℝ) ^ ((l:ℝ) * (1 - om)) := by positivity
    nlinarith
  · rw [ite_eq_right h1]
    exact zero_le

/-- **The failed tests of a family, at all near sites.** -/
theorem family_loss (hL : LevelTests.{v}) {om : ℝ} (h0 : 0 < om) (h1 : om < 1) {ρ K c₀ : ℝ} (n : ℕ)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hc₀ : 0 < c₀) : ∃ A D c : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T r : Time) (m : ℕ) (a : ℤ) (h : ℝ)
        (Q : ℤ → S → Prop), r ≤ T → 1 ≤ m → BoxTests X om h r ρ K c₀ n Q →
        ∃ bad : ℤ → Set S, (∀ᵐ ω ∂X.law, ∀ i, ω ∉ bad i → Q i ω) ∧
          ∑' i : ℤ, X.law ({ω | clocksOf X.N X.B ω ∈ nearField X T r m a h i} ∩ bad i) ≤
            lateLoss X T r m a om h A D c := by
  obtain ⟨C,c,Dl,hC,hc,hD,body⟩ := hL om h0 h1
  obtain ⟨A,D,c',hA,hD',hc',sum⟩ := tests_cost h1 n hρ hK hc₀ (A₁ := 2*C) (D₁ := Dl) (c₁ := c)
    (by linarith) hD hc
  refine ⟨A,D,c',hA,hD',hc',fun S _ X T r m a h Q hr hm hT => ?_⟩
  obtain ⟨ι,I,x,v,F,f1,f2,f3,f4,f5⟩ := hT
  let N : ℤ → Set S := fun i => {ω | clocksOf X.N X.B ω ∈ nearField X T r m a h i}
  let E : ℕ → ι → ℤ → Set S := fun L j i => boxFails X (2 ^ L) (r - v j) (F L j) (i + x j)
  refine ⟨fun i => ⋃ L, ⋃ j ∈ I L, E L j i,?_,?_⟩
  · filter_upwards [f5] with ω hω i hi
    exact hω i fun L j hj hb => hi (mem_iUnion.2 ⟨L,mem_iUnion₂.2 ⟨j,hj,hb⟩⟩)
  · calc _ ≤ ∑' i : ℤ, ∑' L, ∑ j ∈ I L, X.law (N i ∩ E L j i) := by
          refine tsum_le_tsum fun i => ?_
          rw [inter_iUnion]
          refine (measure_iUnion_le _).trans (tsum_le_tsum fun L => ?_)
          rw [inter_iUnion₂]
          exact measure_biUnion_finset_le _ _
      _ = ∑' L, ∑ j ∈ I L, ∑' i : ℤ, X.law (N i ∩ E L j i) := by
          rw [tsum_comm]
          exact tsum_congr fun L => Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
      _ ≤ _ := sum I (fun L j => ∑' i : ℤ, X.law (N i ∩ E L j i))
          (fun h => countCut X T m a h r) h (countCut_mono X hr hm a) (fun L j hj => (f1 L j hj).1)
          f2 fun L j hj => by
            have := site_loss X hC hc h1 body hr hm a h (x j) (v j) L
              (q := K * Real.exp (-c₀ * (2:ℝ) ^ ((L:ℝ) * (1 - om)))) (by positivity)
              (F := F L j) (f3 L j) (f4 L j hj)
            exact this

end TetrominoDeposition.Mix
