/-
Le Chen. A start reaching both ends, at every large age. Book, Chapter 15. The coins live on
the enlarged space.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.Search
public import TetrominoDeposition.Cell.TwoProfiles.Search.Cost
public import TetrominoDeposition.Cell.TwoProfiles.Search.Scale
public import TetrominoDeposition.Cell.TwoProfiles.Comparison
public import TetrominoDeposition.Cell.EvenVelocity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell Endgame Shells.Variables

universe u

/-- An integer variable stays in a bounded range up to any small cost. -/
lemma exists_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → ℤ} (hx : Measurable x) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, P.real {ω | (R:ℤ) < |x ω|} ≤ ε := by
  let s : ℕ → Set Ω := fun R => {ω | (R:ℤ) < |x ω|}
  have hs : ∀ R, MeasurableSet (s R) := fun R =>
    hx (show MeasurableSet {z : ℤ | (R:ℤ) < |z|} from (to_countable _).measurableSet)
  have ha : Antitone s := fun a b hab ω (h : (b:ℤ) < |x ω|) =>
    show (a:ℤ) < |x ω| from lt_of_le_of_lt (by exact_mod_cast hab) h
  have he : ⋂ R, s R = ∅ := by
    refine eq_empty_of_forall_notMem fun ω h => ?_
    have h1 : (((x ω).natAbs : ℕ) : ℤ) < |x ω| := mem_iInter.mp h (x ω).natAbs
    rw [Int.natCast_natAbs] at h1
    exact lt_irrefl _ h1
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun R => (hs R).nullMeasurableSet) ha
    ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  obtain ⟨R, hR⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨R, ENNReal.toReal_le_of_le_ofReal hε.le hR.le⟩

/-- The failure probability at 2ⁿ of order √t beats every power of t. -/
lemma failure_small {κ : ℝ} (hκ : 0 < κ) (q : ℕ) :
    ∀ᶠ t : ℝ in atTop, 4 * exp (-(κ * (√t / 2))) ≤ 1 / t ^ q / 2 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * q : ℕ) : ℝ) (κ / 2)
    (by positivity)).comp tendsto_sqrt_atTop
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 8 by norm_num)),
    eventually_gt_atTop 0] with t h1 ht
  simp only [Function.comp_apply, rpow_natCast, pow_mul, sq_sqrt ht.le] at h1
  have hp : 0 < t ^ q := by positivity
  rw [div_div, le_div_iff₀ (by positivity)]
  have e : -(κ * (√t / 2)) = -(κ / 2) * √t := by ring
  rw [e]
  nlinarith

/-- `BothEnds` at every large age, on the clocks with coins: m is of order
B(t)², the mean cost counted on success is at most C B(t) and the failure probability is below
any fixed power of 1/t. The constants precede the clock space. -/
theorem bothEnds_supply {α : unitInterval} {v B : ℝ → ℝ}
    (hI : ∀ t, 0 < t → t * kappa v (1 / B t) = B t) (hl : Tendsto B atTop atTop)
    (hdir : Ring.Join.Directions.{u} α (v 0) B) (hd : DirectionBounds.{u} α v B) (q : ℕ) :
    ∃ c₁ C t₀ : ℝ, 0 < c₁ ∧ 0 < C ∧ 1 ≤ t₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        ∀ t : Time, t₀ ≤ (t:ℝ) → 0 < B t ∧ ∃ m R : ℕ, 1 ≤ m ∧ c₁ * B t ^ 2 ≤ m ∧
          (m:ℝ) ≤ B t ^ 2 ∧
          BothEnds (P.prod coins) (N ∘ Prod.fst) (M ∘ Prod.fst) t m R (C * B t) (1 / t ^ q) := by
  obtain ⟨c, A, t₁, hc, hA, hfacts⟩ := directions_facts hdir
  obtain ⟨κ, hκ, hsearch⟩ := search.{u} hc hA
  obtain ⟨L, t₂, hL, hflat⟩ := flat_mean hl hd
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hl.eventually_gt_atTop 0)
  set c₀ := min (c / 2) 1 with hc₀
  have hc₀p : 0 < c₀ := lt_min (by positivity) one_pos
  have hB2 : Tendsto (fun t => c₀ * B t ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp hl).const_mul_atTop hc₀p
  obtain ⟨t₃, h₃⟩ := eventually_atTop.mp ((failure_small hκ q).and
    ((hB2.eventually_ge_atTop 1).and ((tendsto_sqrt_atTop.eventually_ge_atTop
      (max (max T t₁) 1)).and (eventually_ge_atTop (max (max T t₂) 1)))))
  refine ⟨c₀ / 2, 2 * ((A + 1) / c) * (1 + 32 / κ ^ 2) + 2 * L, max t₃ 1, by positivity,
    by positivity, le_max_right _ _, ?_⟩
  intro Ω _ P _ N M hm t ht
  obtain ⟨hfail, hm1, hsq, htT⟩ := h₃ t ((le_max_left _ _).trans ht)
  have hsqT : T ≤ √t := (le_max_left _ _).trans ((le_max_left _ _).trans hsq)
  have hsq1 : t₁ ≤ √t := (le_max_right _ _).trans ((le_max_left _ _).trans hsq)
  have hs1 : 1 ≤ √(t:ℝ) := (le_max_right _ _).trans hsq
  have ht1 : (1:ℝ) ≤ t := (le_max_right _ _).trans htT
  have ht0 : (0:ℝ) < t := one_pos.trans_le ht1
  have hb : 0 < B t := hT t ((le_max_left _ _).trans ((le_max_left _ _).trans htT))
  have ht2 : t₂ ≤ (t:ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans htT)
  have hconv : ConvexOn ℝ univ v := by
    obtain ⟨_, _, _, _, _, hv⟩ := hd
    rw [← (hv Ω P N M hm).1]
    exact cell_convex hm
  -- the number of attempts
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hs1 (one_lt_two : (1:ℝ) < 2)
  have hn2' : √(t:ℝ) / 2 ≤ 2 ^ n := by rw [pow_succ] at hn2; linarith
  -- the distance
  set m := ⌊c₀ * B t ^ 2⌋₊ with hmdef
  have hmle : (m:ℝ) ≤ c₀ * B t ^ 2 := Nat.floor_le (by positivity)
  have hmpos : 1 ≤ m := Nat.le_floor (by simpa using hm1)
  have hmge : c₀ / 2 * B t ^ 2 ≤ m := by
    have h1 := Nat.lt_floor_add_one (c₀ * B t ^ 2)
    have h2 : (1:ℝ) ≤ m := by exact_mod_cast hmpos
    linarith
  have hB0 : 0 ≤ B t ^ 2 := sq_nonneg _
  have hmB : (m:ℝ) ≤ B t ^ 2 := hmle.trans
    (mul_le_of_le_one_left hB0 (min_le_right _ _))
  -- the choices at durations t/2ᵏ
  have hdur : ∀ k ≤ n, √(t:ℝ) ≤ (t:ℝ) / (2 ^ k : ℕ) := fun k hk => by
    have h2k : ((2 ^ k : ℕ) : ℝ) ≤ √t := by
      push_cast
      exact (pow_le_pow_right₀ one_le_two hk).trans hn1
    rw [le_div_iff₀ (by positivity)]
    calc √(t:ℝ) * (2 ^ k : ℕ) ≤ √t * √t := by gcongr
      _ = t := mul_self_sqrt ht0.le
  have hF : ∀ k, ∃ F : Bool → Catalogue × ℝ → ℤ × ℤ, k ≤ n →
      StepFacts P N M F (t / (2 ^ k : ℕ)) (v 0) (B ((t:ℝ) / (2 ^ k : ℕ))) c A := fun k => by
    by_cases hk : k ≤ n
    · obtain ⟨F, h⟩ := hfacts (t / (2 ^ k : ℕ)) (by
        push_cast
        have := hsq1.trans (hdur k hk)
        push_cast at this
        exact this)
      refine ⟨F, fun _ => ?_⟩
      have := h Ω P N M hm
      simpa using this
    · exact ⟨fun _ _ => 0, fun h => absurd h hk⟩
  choose F hF using hF
  obtain ⟨A₁, k, x, hA₁, hk, hx, hprob, hki, hkm, hends⟩ :=
    hsearch (F := F) (t := t) (v := v 0) (b := B t) (β := fun k => B ((t:ℝ) / (2 ^ k : ℕ)))
      (m := m) (n := n) hm hmpos (fun k hk => by
        have hj : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hjp : (0:ℝ) < (2 ^ k : ℕ) := by positivity
        have hbk : 0 < B ((t:ℝ) / (2 ^ k : ℕ)) := hT _ (hsqT.trans (hdur k hk))
        have hsle : (t:ℝ) / (2 ^ k : ℕ) ≤ t := div_le_self ht0.le (by exact_mod_cast hj)
        refine ⟨hbk, scale_mono hconv hI (div_pos ht0 hjp) hsle hbk hb, hF k hk, ?_⟩
        have hw := pieces_width hconv hI ht0 hj hbk hb
        calc (m:ℝ) ≤ c₀ * B t ^ 2 := hmle
          _ ≤ c / 2 * B t ^ 2 := by gcongr; exact min_le_left _ _
          _ ≤ c / 2 * ((2 ^ k : ℕ) * B ((t:ℝ) / (2 ^ k : ℕ)) ^ 2) := by gcongr
          _ = _ := by ring)
  -- good clocks and a bounded start
  have hε : 0 < 1 / (t:ℝ) ^ q / 2 := by positivity
  have hprob' : (P.prod coins).real A₁ᶜ ≤ 1 / (t:ℝ) ^ q / 2 := by
    refine hprob.trans (le_trans ?_ hfail)
    gcongr
  obtain ⟨R, hR⟩ := exists_range (P := P.prod coins) hx hε
  have hgood : ∀ᵐ p ∂(P.prod coins), good (N p.1) :=
    Measure.quasiMeasurePreserving_fst.ae (depth_and_good (P := P) (N := N) hm.1).2
  obtain ⟨Z, hZ, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  set R₁ : Set (Ω × (ℕ → ℝ)) := {p | |x p| ≤ (R:ℤ)} with hR₁
  have hR₁m : MeasurableSet R₁ :=
    hx (show MeasurableSet {z : ℤ | |z| ≤ (R:ℤ)} from (to_countable _).measurableSet)
  obtain ⟨i0, l0⟩ := hflat Ω P N M hm t ht2 0
  obtain ⟨im, lm⟩ := hflat Ω P N M hm t ht2 m
  obtain ⟨hDi, hDle⟩ := endCost_mean (P := P) (N := N) (M := M) (t := t) (m := m) (v := v 0)
    (a := B t * ((A + 1) / c)) (by positivity) i0 im l0 lm (f := fun p => (2:ℝ) ^ k p)
    (fun p => by positivity) hki hkm (A₁ ∩ R₁ ∩ Zᶜ)
  refine ⟨hb, m, R, hmpos, hmge, hmB, A₁ ∩ R₁ ∩ Zᶜ, R₁.piecewise x (fun _ => 0),
    fun p => endCost N M t m (v 0) (B t * ((A + 1) / c) * 2 ^ k p) p.1,
    (hA₁.inter hR₁m).inter hZm.compl, hx.piecewise hR₁m measurable_const, ?_, hDi, ?_, ?_, ?_⟩
  · intro p
    by_cases h : p ∈ R₁
    · rw [Set.piecewise_eq_of_mem _ _ _ h]; exact h
    · simp [h]
  · rintro p ⟨⟨h1, h2⟩, h3⟩
    have hg : good (N p.1) := by
      by_contra h
      exact h3 (hZ h)
    obtain ⟨e1, e2, e3, e4⟩ := hends p h1 hg
    have ex : R₁.piecewise x (fun _ => 0) p = x p := Set.piecewise_eq_of_mem _ _ _ h2
    have ec : B t / c * ((A + 1) * 2 ^ k p) = B t * ((A + 1) / c) * 2 ^ k p := by ring
    rw [ec] at e3 e4
    rw [ex]
    exact ⟨hg, e1, e2, e3, e4⟩
  · exact hDle.trans_eq (by ring)
  · have hsub : (A₁ ∩ R₁ ∩ Zᶜ)ᶜ ⊆ (A₁ᶜ ∪ {p | (R:ℤ) < |x p|}) ∪ Z := by
      intro p hp
      by_contra hn
      simp only [mem_union, not_or, mem_compl_iff, not_not] at hn
      have hx' : |x p| ≤ (R:ℤ) := le_of_not_gt hn.1.2
      exact hp ⟨⟨hn.1.1, hx'⟩, hn.2⟩
    have u1 := measureReal_union_le (μ := P.prod coins) (A₁ᶜ ∪ {p | (R:ℤ) < |x p|}) Z
    have u2 := measureReal_union_le (μ := P.prod coins) A₁ᶜ {p | (R:ℤ) < |x p|}
    have hZr : (P.prod coins).real Z = 0 := by simp [Measure.real, hZ0]
    have h0 := measureReal_mono (μ := P.prod coins) hsub
    linarith

end TetrominoDeposition.Cell.TwoProfiles
