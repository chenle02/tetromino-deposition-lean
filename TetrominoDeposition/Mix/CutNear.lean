/-
Le Chen. Proof of D9 of plan (c), for L:mix-options: the distance at the cut, E:mix-68. The
diameter lemma at the sticky duration N = n^(1+ζ) puts every option path of small slack near
one of the two witnesses. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutOptionsTarget
public import TetrominoDeposition.Exchange.OptionsNear
import TetrominoDeposition.Exchange.OptionsTight
import TetrominoDeposition.Mix.CutSizes
import TetrominoDeposition.Mix.CutWitness.Paths
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

universe v

namespace TetrominoDeposition.Mix

open Ages (Diagram)
open Exchange Exchange.Weights Shells

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

/-- The sticky gradients at all ages up to the horizon T, near the reached sites. -/
def FlatAt (T R : ℝ) (ω : S) : Prop :=
  ∀ s ∈ Icc 0 T, ∀ x x' : ℤ, |(x : ℝ)| ≤ 32 * T + 5 → |x' - x| ≤ 3 →
    |X.score 0 s 0 x' ω - X.score 0 s 0 x ω| ≤ R

/-- The same gradients in launches. -/
lemma gradients_at {ω : S} (hn : Graphical.good (X.N ω)) {T R N : ℝ} (hN : X.α * N = T)
    (h : FlatAt X T R ω) : GradientsAt (X.N ω) (X.B ω) N (32 * X.α) (R / X.d) := by
  have hd := CutWitness.root_pos X
  intro t h0 h1 x x' hx hxx
  have hx' : |(x : ℝ)| ≤ 32 * T + 5 := by rw [← hN]; linarith
  have h2 : |cont (X.N ω) (X.B ω) (N - t).toNNReal x' - cont (X.N ω) (X.B ω) (N - t).toNNReal x|
      ≤ R / X.d := by
    rw [le_div_iff₀ hd,mul_comm]
    exact CutWitness.cont_close X hn h hN h0 h1 hx' hxx
  obtain ⟨h3,h4⟩ := abs_le.mp h2
  dsimp only
  rw [cont_coe hn,cont_coe hn,← WithBot.coe_add,← WithBot.coe_add]
  exact ⟨WithBot.coe_le_coe.mpr (by linarith),WithBot.coe_le_coe.mpr (by linarith)⟩

/-- The deterministic part of E:mix-68. The lists are tight at the tolerance As of the scale, in
launches As / d. -/
theorem near_witness {hor : ℕ → ℝ} {n : ℕ} {l : Ordered.Offers} {o : Cut} {ω : S}
    {Y : Cell.AxisZ} (hA : (cutSystem X hor n l o ω Y).Admissible) {T As w₁ w : ℝ}
    (hT : X.α * hor n = T) (hflat : FlatAt X T (Real.log (2 + n) ^ 3) ω)
    (hreach : PriceSample.reachVal (X.N ω) (X.B ω) (hor n).toNNReal (hor n) l ≤ 31 * T)
    (hP : PathsAt (X.N ω) (X.B ω) (hor n) l o ((5 * Real.log (2 + n) ^ 3 + 5) / X.d))
    (h1 : Tight (X.N ω) (X.B ω) (hor n).toNNReal (As / X.d) w₁ l)
    (h2 : Tight (X.N ω) (X.B ω) (hor n).toNNReal (As / X.d) w₁ (single l))
    (hAs : 5 * Real.log (2 + n) ^ 4 + 1 + Real.log (2 + n) ^ 3 ≤ As)
    (hAs' : 5 * Real.log (2 + n) ^ 3 + 5 ≤ As) (hw : w₁ + 3 ≤ w) :
    (cutSystem X hor n l o ω Y).NearCut (cutSlack X n)
      ((1 + 2 * Real.log (2 + n) ^ 3) / X.d) w := by
  have hd := CutWitness.root_pos X
  have hd1 := CutWitness.root_le_one X
  have hR : 0 ≤ Real.log (2 + n) ^ 3 :=
    pow_nonneg (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])) 3
  have hN0 : 0 ≤ hor n := (hA.time.1.trans hA.time.2).le
  have hT0 : 0 ≤ T := hT ▸ mul_nonneg X.pos.le hN0
  have one : 1 ≤ 1 / X.d := (one_le_div hd).mpr hd1
  have hr : PriceSample.reachVal (X.N ω) (X.B ω) (hor n).toNNReal ((hor n).toNNReal:ℝ) l ≤
      32 * X.α * hor n + 5 := by
    rw [Real.coe_toNNReal _ hN0,mul_assoc,hT]
    linarith
  have key := System.near_cut (s := cutSystem X hor n l o ω Y) (L := cutSlack X n) hA
    (gradients_at X hA.good hT hflat) hr hP (div_le_div_of_nonneg_right hAs' hd.le) h1 h2 (by
      have : 5 * cutSlack X n + 1 + Real.log (2 + n) ^ 3 / X.d ≤
          (5 * Real.log (2 + n) ^ 4 + 1 + Real.log (2 + n) ^ 3) / X.d := by
        rw [cutSlack,add_div,add_div,mul_div_assoc]
        linarith
      exact this.trans (div_le_div_of_nonneg_right hAs hd.le))
  intro o' ho J p c hc
  obtain ⟨k1,k2⟩ := key o' ho J p c hc
  refine ⟨k1.trans ?_,fun h a ha h0 => (k2 h a ha h0).trans hw⟩
  have k3 : 0 ≤ Real.log (2 + n) ^ 3 / X.d := div_nonneg hR hd.le
  rw [add_div,mul_div_assoc]
  linarith

end OneDiagram

/-! ### The diameter event -/

/-- Both lists are tight at the duration T, off two events of small probability. -/
theorem lists_tight (HD : UniformDiameter.{v}) : ∃ c₁ C T₀ : ℝ, 0 < c₁ ∧ 1 ≤ C ∧ 1 ≤ T₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (T A As N : ℝ), T₀ ≤ T → IsScale X T A →
      IsScale X (T ^ (1 - 1/4 : ℝ)) As → X.α * N = T → ∀ l : Ordered.Offers, StartsIn T l →
        X.law {ω | ¬ Tight (X.N ω) (X.B ω) N.toNNReal (As / X.d) (T ^ (-c₁) * A ^ 2) l} ≤
          ENNReal.ofReal (C * T ^ (-c₁)) ∧
        X.law {ω | ¬ Tight (X.N ω) (X.B ω) N.toNNReal (As / X.d) (T ^ (-c₁) * A ^ 2)
          (single l)} ≤ ENNReal.ofReal (C * T ^ (-c₁)) := by
  obtain ⟨c,C,T₀,hc,hC,hT₀,H⟩ := HD 1 1 (1/4) le_rfl le_rfl ⟨by norm_num,by norm_num⟩
  refine ⟨c,C,T₀,hc,hC,hT₀,fun S _ X T A As N hT hA hAs hN l hl => ?_⟩
  have hα := X.pos
  have hT0 : 0 < T := by linarith
  have e : T / X.α = N := by rw [← hN,mul_div_cancel_left₀ _ hα.ne']
  have hN0 : 0 ≤ N := e ▸ div_nonneg hT0.le hα.le
  have hm : Measurable (Cell.stored X.N X.B) := Cell.stored_meas X.clocks
  have law : filmLaw X = (X.law.map (Cell.stored X.N X.B)).prod
      (X.law.map (Cell.stored X.N X.B)) := (Measure.map_prod_map _ _ hm hm).symm
  have key (l' : Ordered.Offers) (h : ∀ i, |(l'.site i : ℝ)| ≤ T) :
      X.law {ω | ¬ Tight (X.N ω) (X.B ω) N.toNNReal (As / X.d) (T ^ (-c) * A ^ 2) l'} ≤
        ENNReal.ofReal (C * T ^ (-c)) := by
    refine tight_prob X.clocks ?_
    have h' := (H S X T A As 0 hT hA hAs l'.size (.free l'.site)
      fun i => by rw [Real.rpow_one]; exact h i).2
    rw [law,e] at h'
    rwa [Real.coe_toNNReal _ hN0]
  exact ⟨key l fun i => (hl.2 i).2,key (single l) fun _ => hl.1⟩

/-! ### The comparison of the scales -/

/-- From one size on, the tolerance at the duration N^(3/4) exceeds the slacks, and the distance
N^(-c₁) A_N² is below n^(-c) A_r² at the least radius r = n^(1-ρ/2). -/
theorem near_scales (HS : UniformScale.{v}) {a b R t₀ : ℝ} (hR : PowerRatioWith.{v} a b R t₀)
    {c₁ : ℝ} (hc₁ : 0 < c₁) : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ ρ ζ c : ℝ, 0 < ρ → ρ < 1/2 → ρ ≤ c₁/3 →
    0 < ζ → ζ ≤ ρ → c ≤ c₂ → ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ), ScaleFrom X t₀ A →
        ∀ n : ℕ, n₀ ≤ n →
          t₀ ≤ ((n:ℝ) ^ (1 + ζ)) ^ (1 - 1/4 : ℝ) ∧
          5 * Real.log (2 + n) ^ 4 + 1 + Real.log (2 + n) ^ 3 ≤
            A (((n:ℝ) ^ (1 + ζ)) ^ (1 - 1/4 : ℝ)) ∧
          5 * Real.log (2 + n) ^ 3 + 5 ≤ A (((n:ℝ) ^ (1 + ζ)) ^ (1 - 1/4 : ℝ)) ∧
          ((n:ℝ) ^ (1 + ζ)) ^ (-c₁) * A ((n:ℝ) ^ (1 + ζ)) ^ 2 + 3 ≤
            (n:ℝ) ^ (-c) * A ((n:ℝ) ^ (1 - ρ/2)) ^ 2 := by
  obtain ⟨k,q,s₀,hk,hq,hs₀,hs⟩ := HS
  obtain ⟨-,-,-,-,ht₀,hratio⟩ := hR
  refine ⟨min (c₁/4) (q/2),lt_min (by linarith) (by linarith),?_⟩
  intro ρ ζ c hρ hρ' hρc hζ hζρ hc
  have hcc : c ≤ c₁/4 := hc.trans (min_le_left _ _)
  have hcq : c ≤ q/2 := hc.trans (min_le_right _ _)
  obtain ⟨n₁,h₁⟩ := large_size (ρ := 1/4) (q := q/2) (c := k/10) (by norm_num) (by norm_num)
    (by linarith) (by linarith) 0 (max s₀ t₀)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have pw {e : ℝ} (he : 0 < e) : Tendsto (fun n : ℕ => (n:ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp hn
  obtain ⟨n₂,h₂⟩ := eventually_atTop.mp
    (((pw (show (0:ℝ) < 3/4 by norm_num)).eventually_ge_atTop (max s₀ t₀)).and
      (((pw (show 0 < c₁/4 by linarith)).eventually_ge_atTop 2).and
        ((pw hq).eventually_ge_atTop (6/k^2))))
  refine ⟨max n₁ n₂,((by norm_num : 1 ≤ 3).trans (h₁ n₁ le_rfl).three).trans (le_max_left _ _),?_⟩
  intro S _ X A hA n hnn
  have L := h₁ n ((le_max_left _ _).trans hnn)
  obtain ⟨h3,h4,h5⟩ := h₂ n ((le_max_right _ _).trans hnn)
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast L.three
  have n1 : (1:ℝ) ≤ n := by linarith
  have n0 : (0:ℝ) < n := by linarith
  have up {x y : ℝ} (h : x ≤ y) : (n:ℝ) ^ x ≤ (n:ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le n1 h
  have es : ((n:ℝ) ^ (1 + ζ)) ^ (1 - 1/4 : ℝ) = (n:ℝ) ^ ((1 + ζ) * (1 - 1/4)) :=
    (Real.rpow_mul n0.le _ _).symm
  -- ages
  have age {x : ℝ} (hx : 3/4 ≤ x) : s₀ ≤ (n:ℝ) ^ x ∧ t₀ ≤ (n:ℝ) ^ x :=
    max_le_iff.mp (h3.trans (up hx))
  have low {x : ℝ} (hx : 3/4 ≤ x) : k * (n:ℝ) ^ (x * q) ≤ A ((n:ℝ) ^ x) := by
    have := ((hs S X _ (age hx).1).2 _ (hA _ (age hx).2)).1
    rwa [← Real.rpow_mul n0.le] at this
  have x1 : (3/4:ℝ) ≤ (1 + ζ) * (1 - 1/4) := by nlinarith
  -- the slacks
  have l1 : 1 ≤ Real.log (2 + n) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have l3 : Real.log (2 + n) ^ 3 ≤ Real.log (2 + n) ^ 4 := pow_le_pow_right₀ l1 (by norm_num)
  have l4 : 1 ≤ Real.log (2 + n) ^ 4 := one_le_pow₀ l1
  have big : 10 * Real.log (2 + n) ^ 4 ≤ A (((n:ℝ) ^ (1 + ζ)) ^ (1 - 1/4 : ℝ)) := by
    rw [es]
    refine le_trans ?_ (low x1)
    have h6 := L.slack
    rw [← Real.rpow_mul n0.le] at h6
    have h7 : (n:ℝ) ^ ((1 - 1/4/2) * (q/2)) ≤ (n:ℝ) ^ ((1 + ζ) * (1 - 1/4) * q) :=
      up (by nlinarith)
    nlinarith
  refine ⟨es ▸ (age x1).2,by linarith,by linarith,?_⟩
  -- the distance
  have xr : (3/4:ℝ) ≤ 1 - ρ/2 := by linarith
  have xN : (3/4:ℝ) ≤ 1 + ζ := by linarith
  set Ar := A ((n:ℝ) ^ (1 - ρ/2)) with hAr
  set AN := A ((n:ℝ) ^ (1 + ζ)) with hAN
  have sr := hA _ (age xr).2
  have sN := hA _ (age xN).2
  have r0 : 0 < Ar := one_pos.trans_le sr.1
  have N0 : 0 < AN := one_pos.trans_le sN.1
  have hle : (n:ℝ) ^ (1 - ρ/2) ≤ (n:ℝ) ^ (1 + ζ) := up (by linarith)
  have h6 : AN ^ 2 ≤ (n:ℝ) ^ (1 + ζ - (1 - ρ/2)) * Ar ^ 2 := by
    have h := (hratio S X _ _ _ _ (age xr).2 hle sr sN).2.2
    rw [div_le_iff₀ r0] at h
    have h' := pow_le_pow_left₀ N0.le h 2
    rwa [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_sub n0] at h'
  have h7 : ((n:ℝ) ^ (1 + ζ)) ^ (-c₁) * (n:ℝ) ^ (1 + ζ - (1 - ρ/2)) ≤
      (n:ℝ) ^ (-(c₁/4)) * (n:ℝ) ^ (-c) := by
    rw [← Real.rpow_mul n0.le,← Real.rpow_add n0,← Real.rpow_add n0]
    exact up (by nlinarith)
  have h8 : (n:ℝ) ^ (-(c₁/4)) ≤ 1/2 := by
    rw [Real.rpow_neg n0.le,inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos h4
  have h9 : ((n:ℝ) ^ (1 + ζ)) ^ (-c₁) * AN ^ 2 ≤ (n:ℝ) ^ (-c) / 2 * Ar ^ 2 := by
    calc _ ≤ ((n:ℝ) ^ (1 + ζ)) ^ (-c₁) * ((n:ℝ) ^ (1 + ζ - (1 - ρ/2)) * Ar ^ 2) := by gcongr
      _ = ((n:ℝ) ^ (1 + ζ)) ^ (-c₁) * (n:ℝ) ^ (1 + ζ - (1 - ρ/2)) * Ar ^ 2 := by ring
      _ ≤ (n:ℝ) ^ (-(c₁/4)) * (n:ℝ) ^ (-c) * Ar ^ 2 := by gcongr
      _ ≤ 1/2 * (n:ℝ) ^ (-c) * Ar ^ 2 := by gcongr
      _ = _ := by ring
  have h10 : 6 ≤ (n:ℝ) ^ (-c) * Ar ^ 2 := by
    have k1 := pow_le_pow_left₀ (by positivity) (low xr) 2
    have k2 : (n:ℝ) ^ q ≤ (n:ℝ) ^ (-c) * ((n:ℝ) ^ ((1 - ρ/2) * q)) ^ 2 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul n0.le,← Real.rpow_add n0]
      refine up ?_
      push_cast
      nlinarith
    have h5' : 6/k^2 ≤ (n:ℝ) ^ q := h5
    rw [div_le_iff₀ (by positivity)] at h5'
    calc 6 ≤ (n:ℝ) ^ q * k ^ 2 := h5'
      _ ≤ (n:ℝ) ^ (-c) * ((n:ℝ) ^ ((1 - ρ/2) * q)) ^ 2 * k ^ 2 := by gcongr
      _ = (n:ℝ) ^ (-c) * (k * (n:ℝ) ^ ((1 - ρ/2) * q)) ^ 2 := by ring
      _ ≤ _ := by gcongr
  linarith

end TetrominoDeposition.Mix
