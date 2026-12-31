/-
Le Chen. L:mix-a5, step 2: a touch with a large bond at a winner is paid
by the failed tests of the bonds, at the winner and at the change of colour, with the near
winners counted. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.SpaceTests
public import TetrominoDeposition.Mix.LateFail
public import TetrominoDeposition.Mix.SlabTestsProof
public import TetrominoDeposition.Mix.FailedTestsProof
public import TetrominoDeposition.Mix.RoughTouchProof

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Graphical Cell Cell.IncrementSupply Cell.Competition

universe v

section OneCut

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T r : Time} {m : ℕ}

/-- At a touch the site at the change of colour is near, so the count is at least one. -/
lemma touch_le_count {T r : ℝ} (hr : r ≤ T) (hm : 1 ≤ m) (a : ℤ) (h : ℝ) :
    X.law (touches X T r m a h) ≤ countCut X T m a h r := by
  have pt : ∀ᵐ ω ∂X.law, (touches X T r m a h).indicator (1 : S → ℝ≥0∞) ω ≤
      (touches X T r m a h).indicator (nearCount X T r m a h) ω := by
    filter_upwards [search_event X.clocks.1] with ω hω
    by_cases hC : ω ∈ touches X T r m a h
    · rw [indicator_of_mem hC, indicator_of_mem hC]
      have fin := near_finite hω.1 (physical_le X hr) (marks (X.B ω)) m a (h / X.d)
      have pos := (ncard_pos fin).2 ⟨_,hC.1⟩
      exact Nat.one_le_cast.2 pos
    · rw [indicator_of_notMem hC]
      exact zero_le
  rw [← lintegral_indicator_one₀ (touch_null X hm hr a h)]
  exact lintegral_mono_ae pt

lemma winner_field : ∀ᵐ ω ∂X.law, ∀ T r : Time, r ≤ T → ∀ m : ℕ, 1 ≤ m → ∀ (a : ℤ) (h : ℝ),
    0 ≤ h → ω ∈ touches X T r m a h → ∀ i : ℤ,
      total (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) m a i =
        ((best (X.N ω) (marks (X.B ω)) (X.physical T) m a : ℝ) : WithBot ℝ) →
      clocksOf X.N X.B ω ∈ nearField X T r m a h i := by
  filter_upwards [read_all X, touchPaths S X, near_reads X]
    with ω h1 h2 h3 T r hr m hm a h hh ht i hi
  refine (h3 T r hr m hm a h i).2 ⟨((h2 T r hr m a).2 h).1.1 ht,?_⟩
  refine (near_same h1 hr h i).2 ?_
  rw [hi]
  exact WithBot.coe_le_coe.2 (by linarith [div_nonneg hh (unit_pos X).le])

lemma lateLoss_two (m : ℕ) (a : ℤ) (om h A D c : ℝ) :
    lateLoss X T r m a om h A D c + lateLoss X T r m a om h A D c =
      lateLoss X T r m a om h (2*A) D c := by
  unfold lateLoss
  rw [← two_mul, ← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end OneCut

/-- **Step 2 of L:mix-a5.** The constants depend on ω alone. -/
theorem rough_cost (hS : UniformSpatialSlope.{v}) (hU : UniformRange.{v}) {om : ℝ} (h0 : 0 < om)
    (h1 : om < 1) : ∃ A D c : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T r : Time), 0 < r → r ≤ T →
        ∀ m : ℕ, 1 ≤ m → ∀ (a : ℤ) (n : ℕ), 2 ≤ n →
          X.law (touches X T r m a (16 * 2^n) ∩ roughWin X T r m a (2^n)) ≤
            lateLoss X T r m a om (16 * 2^n) A D c := by
  obtain ⟨K,c₀,hK,hc₀,tests⟩ := bond_tests hS h0 h1
  obtain ⟨A₁,D₁,c₁,hA₁,hD₁,hc₁,one⟩ := family_loss (levelTests_of_range hU) h0 h1 (ρ := 1/32) 0
    (by norm_num) hK hc₀
  obtain ⟨A₂,D₂,c₂,hA₂,hD₂,hc₂,two⟩ := failedTestsSupply (failedTouchOffsetSupply hU) om h0 h1
    (1/32) K c₀ 0 (by norm_num) hK hc₀
  refine ⟨2 * max A₁ A₂,max D₁ D₂,min c₁ c₂,by linarith [le_max_left A₁ A₂],
    hD₁.trans (le_max_left _ _),lt_min hc₁ hc₂,?_⟩
  intro S _ X T r hr hrT m hm a n hn
  set h : ℝ := 16 * 2^n with hh
  have hh0 : 0 ≤ h := by positivity
  obtain ⟨bad,b1,b2⟩ := one S X T r m a h _ hrT hm (tests S X r n hn 0).boxes
  obtain ⟨ι,I,x,v,F,f1,f2,f3,f4,f5⟩ := (tests S X r n hn 1).boxes
  have late := two S X T r hr (by exact_mod_cast hrT) m hm a h hh0 ι I x v f1 f2 F f3 f4
  let W : Set S := ⋃ i : ℤ, {ω | clocksOf X.N X.B ω ∈ nearField X T r m a h i} ∩ bad i
  let V : Set S := {ω | ω ∈ touches X T r m a h ∧ ∃ L, ∃ j ∈ I L,
    ω ∈ boxFails X (2 ^ L) (r - v j) (F L j) (touchCut X T r m a ω + x j)}
  have cover : X.law (touches X T r m a h ∩ roughWin X T r m a (2^n)) ≤ X.law (W ∪ V) := by
    refine measure_mono_ae ?_
    filter_upwards [winner_field X, b1, f5] with ω g1 g2 g3 hω
    obtain ⟨ht,hw⟩ := hω
    obtain ⟨i,hi,hc⟩ := rough_centre X hw
    rcases hc with hc | hc
    · refine Or.inl (mem_iUnion.2 ⟨i,g1 T r hrT m hm a h hh0 ht i hi,?_⟩)
      by_contra hb
      have := g2 i hb
      rw [add_zero] at this
      exact hc this
    · refine Or.inr ⟨ht,?_⟩
      by_contra hb
      push Not at hb
      exact hc (g3 _ hb)
  have cW : X.law W ≤ lateLoss X T r m a om h (max A₁ A₂) (max D₁ D₂) (min c₁ c₂) :=
    (measure_iUnion_le _).trans (b2.trans (lateLoss_mono X hrT hm a om h (le_max_left _ _)
      (le_max_left _ _) (min_le_left _ _)))
  have cV : X.law V ≤ lateLoss X T r m a om h (max A₁ A₂) (max D₁ D₂) (min c₁ c₂) := by
    refine late.trans (le_trans ?_ (lateLoss_mono X hrT hm a om h (le_max_right _ _)
      (le_max_right _ _) (min_le_right _ _)))
    unfold lateLoss
    refine mul_le_mul_right (tsum_le_tsum fun l => ?_) _
    split_ifs
    · exact mul_le_mul_right (touch_le_count X (by exact_mod_cast hrT) hm a _) _
    · exact le_rfl
  exact cover.trans ((measure_union_le _ _).trans
    ((add_le_add cW cV).trans_eq (lateLoss_two X m a om h _ _ _)))

end TetrominoDeposition.Mix
