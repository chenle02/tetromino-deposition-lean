/-
Le Chen. The tests of all levels above a local test, with their
total chance. A redraw of the box of the largest failed level changes the best rewards by a
multiple of its radius with probability at least one half. The scheme is that of
`Cell/SiteRedrawLevels.lean`. Book, Chapter 19, L:mix-a14.
-/
module

public import TetrominoDeposition.Mix.LevelTestsTarget
public import TetrominoDeposition.Mix.CalmTest
public import TetrominoDeposition.Mix.LevelRange
public import TetrominoDeposition.Mix.LevelNumbers

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf field_paths)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

variable {L J J' : ℕ}

lemma levelRad_cast (L J : ℕ) : ((levelRad L J : Time) : ℝ) = 2 ^ (L + 9*J) := by
  rw [levelRad]; push_cast; rfl

lemma levelRad_mono (h : J ≤ J') : levelRad L J ≤ levelRad L J' :=
  pow_le_pow_right₀ one_le_two (by omega)

/-- Two scales below the level J fit into it together. -/
lemma pow_fit {p q r : ℕ} (h1 : p < r) (h2 : q < r) : (2:Time) ^ p + 2 ^ q ≤ 2 ^ r := by
  obtain ⟨s,rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1,by omega⟩
  have g1 : (2:Time) ^ p ≤ 2 ^ s := pow_le_pow_right₀ one_le_two (by omega)
  have g2 : (2:Time) ^ q ≤ 2 ^ s := pow_le_pow_right₀ one_le_two (by omega)
  rw [pow_succ, mul_two]
  exact add_le_add g1 g2

lemma near_both {u v k l : ℝ} (h1 : u ≤ v + k) (h2 : v ≤ u + k) (h : k ≤ l) : |u - v| ≤ l :=
  abs_le.2 ⟨by linarith,by linarith⟩

/-- **The level tests.** -/
theorem levelTests_of_range.{v} : LevelTestsSupply.{v} := by
  intro hU om h0 h1
  obtain ⟨Cr,cr,hCr,hcr,hU⟩ := hU om h0 h1
  obtain ⟨C,c,hC,hc,num⟩ := level_numbers h0 h1 hCr hcr
  refine ⟨C,c,712,hC,hc,by norm_num,?_⟩
  intro S _ X i b L R Z F₀ hF₀
  let A : ℕ → Time := fun J => b - R J
  let Y : ℕ → Finset ℤ := fun J => sitesIn i (R J)
  have hR (J) : ((R J : Time) : ℝ) = 2 ^ (L + 9*J) := levelRad_cast L J
  have hR1 (J) : 1 ≤ ((R J : Time) : ℝ) := by rw [hR]; exact one_le_pow₀ one_le_two
  have hAb (J) : A J ≤ b := tsub_le_self
  have hA (J J' : ℕ) (h : J ≤ J') : A J' ≤ A J := tsub_le_tsub_left (levelRad_mono h) b
  have hT (J) : (b:ℝ) - (A J : Time) ≤ 2 * (R J : Time) := by
    have g : (b:ℝ) ≤ (A J : Time) + (R J : Time) := by exact_mod_cast le_tsub_add
    linarith [hR1 J]
  have hR9 (J) : ((R (J+1) : Time) : ℝ) = 512 * (R J : Time) := by
    rw [hR, hR, show L + 9 * (J+1) = 9 + (L + 9*J) by ring, pow_add]
    norm_num
  choose F mF pF oldF newF using fun J => calm_test X (hR1 J) (hAb J) (hT J) (Y J) i (R J)
  choose Ψ lΨ sΨ pΨ using fun J => range_tests X hU (A J) i (L + 9*J + 6)
  let D : ℕ → Set ClockField := fun J => boxTest X (nearSites (R J) (Y J)) (A J) b (F J)
  let Q : ℕ → Set ClockField := fun J =>
    riskSet X.law X.N X.B (Z J) (X.physical (A J)) (X.physical b) (Z (J+1)) (X.physical (A (J+1)))
      (X.physical b) (D J)
  let P : (J : ℕ) → Fin J × Fin 9 → Set ClockField := fun J p => Ψ p.1 (9*(J - 1 - p.1) + p.2)
  let Φ : ℕ → Set ClockField := fun J => Nat.casesOn J F₀ fun J => (D J ∪ Q J) ∪ ⋃ p, P J p
  have hΦ (J) : Φ (J+1) = (D J ∪ Q J) ∪ ⋃ p, P J p := rfl
  have hΦΨ (J e) : Ψ J e ⊆ Φ (J + e/9 + 1 + 1) := by
    intro x hx
    rw [hΦ]
    refine Or.inr (mem_iUnion.2 ⟨(⟨J,by omega⟩,⟨e % 9,Nat.mod_lt _ (by norm_num)⟩),?_⟩)
    have g : 9*(J + e/9 + 1 - 1 - J) + e % 9 = e := by omega
    change x ∈ Ψ J (9*(J + e/9 + 1 - 1 - J) + e % 9)
    rwa [g]
  -- locality
  have nearZ (J) : nearSites (R J) (Y J) ⊆ Z (J+1) := by
    rintro z ⟨y,hy,hz⟩
    have g1 := mem_sitesIn.1 hy
    have g2 := abs_sub_le (z:ℝ) y i
    have g3 := hR1 J
    change |(z:ℝ) - i| ≤ (R (J+1) : Time)
    rw [hR9]
    linarith
  have hD (J) : IsLocal (strip (Z (J+1)) (X.physical (A (J+1))) (X.physical b)) (D J) :=
    (boxTest_local X (mF J)).mono (strip_grow X (nearZ J) (hA J (J+1) (Nat.le_succ J)) le_rfl)
  have mD (J) : MeasurableSet (D J) := IsLocal.measurableSet (hD J)
  have hP (J) (p : Fin J × Fin 9) :
      IsLocal (strip (Z (J+1)) (X.physical (A (J+1))) (X.physical b)) (P J p) := by
    obtain ⟨⟨j,hj⟩,⟨s,hs⟩⟩ := p
    have ex : 9*(J - 1 - j) + s + (L + 9*j + 6) < L + 9*(J+1) := by omega
    refine (lΨ j (9*(J - 1 - j) + s)).mono (strip_grow X (fun z hz => ?_) ?_ (hAb j))
    · change |(z:ℝ) - i| ≤ (R (J+1) : Time)
      rw [hR]
      exact le_trans hz (pow_le_pow_right₀ one_le_two ex.le)
    · change b - R (J+1) ≤ b - R j - _
      rw [tsub_tsub]
      exact tsub_le_tsub_left (pow_fit (by omega) ex) b
  have hΦl (J) : IsLocal (strip (Z J) (X.physical (A J)) (X.physical b)) (Φ J) := by
    cases J with
    | zero => exact hF₀
    | succ J =>
      rw [hΦ]
      exact ((hD J).union (riskSet_local X.clocks _ _ _ _ _ _ (mD J))).union (.iUnion (hP J))
  refine ⟨Φ,D,rfl,hΦl,mD,fun J => ?_,fun J => ?_,fun J => ?_⟩
  · -- the chance of the level J+1
    have q1 : X.law {ω | clocksOf X.N X.B ω ∈ Q J} ≤ 2 * X.law {ω | clocksOf X.N X.B ω ∈ D J} :=
      risk_prob X.clocks (phys_mono X (hAb J)) (phys_mono X (hAb (J+1)))
        (fun p _ v hv => hv.2.2) (hD J)
    let B : ℝ := Cr * Real.exp (-(cr / 4096 * (2:ℝ) ^ (((L + 9 * (J+1) : ℕ) : ℝ) * (1 - om))))
    have hB : 0 ≤ B := by positivity
    have q2 (p : Fin J × Fin 9) : X.law {ω | clocksOf X.N X.B ω ∈ P J p} ≤ ENNReal.ofReal B := by
      obtain ⟨⟨j,hj⟩,⟨s,hs⟩⟩ := p
      refine (pΨ j (9*(J - 1 - j) + s)).trans (ENNReal.ofReal_le_ofReal ?_)
      have g := scale_shift h0 h1 (N := L + 9*(J+1)) (k := 9*(J - 1 - j) + s + (L + 9*j + 6))
        (by omega)
      have g' := mul_le_mul_of_nonneg_left g (show 0 ≤ cr/4096 by positivity)
      rw [← mul_assoc, div_mul_cancel₀ cr (by norm_num : (4096:ℝ) ≠ 0)] at g'
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg g')) hCr.le
    have q3 : X.law {ω | clocksOf X.N X.B ω ∈ ⋃ p, P J p} ≤ ENNReal.ofReal ((9*J : ℕ) * B) := by
      have e : {ω | clocksOf X.N X.B ω ∈ ⋃ p, P J p} = ⋃ p, {ω | clocksOf X.N X.B ω ∈ P J p} := by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion]
      rw [e]
      refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun p _ => q2 p).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm J 9]
    have card : ((Y J).card : ℝ) ≤ 2 * 2 ^ (L + 9*J) + 1 := by
      rw [← hR]
      exact card_sitesIn i (by linarith [hR1 J])
    have q4 : X.law {ω | clocksOf X.N X.B ω ∈ D J} + X.law {ω | clocksOf X.N X.B ω ∈ Q J} ≤
        ENNReal.ofReal (18 * (2 * 2 ^ (L + 9*J) + 1) * Real.exp (-3 * 2 ^ (L + 9*J))) := by
      calc _ ≤ 3 * X.law {ω | clocksOf X.N X.B ω ∈ D J} := by
            refine (add_le_add le_rfl q1).trans_eq ?_
            ring
        _ ≤ 3 * ENNReal.ofReal (6 * (Y J).card * Real.exp (-3 * (R J : Time))) :=
            mul_le_mul' le_rfl (pF J)
        _ = ENNReal.ofReal (3 * (6 * (Y J).card * Real.exp (-3 * (R J : Time)))) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_ofNat]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hR, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [hΦ]
    refine (measure_union_le ({ω | clocksOf X.N X.B ω ∈ D J} ∪ {ω | clocksOf X.N X.B ω ∈ Q J})
      {ω | clocksOf X.N X.B ω ∈ ⋃ p, P J p}).trans ?_
    refine (add_le_add ((measure_union_le _ _).trans q4) q3).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (num L J)
  · -- a redraw is bad with probability at most one half
    filter_upwards [field_paths X.clocks] with ω hω pass
    by_contra g
    refine pass (J+1) (Nat.lt_succ_self J) ?_
    rw [hΦ]
    refine Or.inl (Or.inr ?_)
    change (1/2 : ℝ≥0∞) < redrawChance X.law X.N X.B (Z J) (X.physical (A J)) (X.physical b) (D J)
      (boxField (X.physical (A (J+1))) (X.physical b)
        (Cell.region (strip (Z (J+1)) (X.physical (A (J+1))) (X.physical b)) (clocksOf X.N X.B ω)))
    rw [redrawChance_inside X.clocks (phys_mono X (hAb J)) (phys_mono X (hAb (J+1)))
      (fun p _ v hv => hv.2.2) (hD J) hω]
    exact not_le.1 g
  · -- the effect of a good redraw
    have good₁ : ∀ᵐ w ∂(X.law.prod X.law), good (eClocks X w.1) :=
      Measure.quasiMeasurePreserving_fst.ae
        ((Cell.search_event (Bridge.noise_law X).clocks).mono fun _ g => g.1)
    filter_upwards [good₁, Measure.quasiMeasurePreserving_fst.ae (oldF J),
      Measure.quasiMeasurePreserving_fst.ae (sΨ J), newF J, redraw_pair X (hAb J) i (R J)]
      with w hn old range new pair x x' pass
    have hd := (unit_pos X).le
    have hd1 : X.d ≤ 1 := Real.sqrt_le_one.mpr X.α.2.2
    have r1 := hR1 J
    have test := old fun g => pass (J+1) (Nat.lt_succ_self J) (Or.inl (Or.inl g))
    have calm : ∀ y₀ : ℤ, |(y₀:ℝ) - i| ≤ (R J : Time) → ∀ t ∈ Icc (A J) b,
        ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ),
          NoiseRoute X.d (fieldE X x) (fieldS X x) (A J) e t y₀ c y q →
            |(y:ℝ) - y₀| ≤ 50 * (R J : Time) ∧ |q| ≤ 50 * (R J : Time) :=
      fun y₀ hy t ht e c y q k => test.calm hd hd1 (mem_sitesIn.2 hy) ht k
    have near := range fun e g => pass (J + e/9 + 1 + 1) (by omega) (hΦΨ J e g)
    have e6 : (2:ℝ) ^ (L + 9*J + 6) = 64 * (R J : Time) := by rw [hR, pow_add]; ring
    rw [e6] at near
    have flat : ∀ y z : ℤ, |(y:ℝ) - i| ≤ (R J : Time) + 50 * (R J : Time) →
        |(z:ℝ) - i| ≤ (R J : Time) + 50 * (R J : Time) →
        layerBest X.d (fieldE X x) (fieldS X x) true (A J) y ≤
          layerBest X.d (fieldE X x) (fieldS X x) true (A J) z + 256 * (R J : Time) := by
      intro y z hy hz
      have g1 := (abs_le.1 (near y (by linarith))).2
      have g2 := (abs_le.1 (near z (by linarith))).1
      change layerBest X.d (eClocks X w.1) (sNoise X w.1) true (A J) y ≤
        layerBest X.d (eClocks X w.1) (sNoise X w.1) true (A J) z + 256 * (R J : Time)
      linarith
    refine ⟨fun y z hy hz => ?_,fun hx' => ?_⟩
    · have g1 := flat_top hn (hAb J) calm flat hy hz
      have g2 := flat_top hn (hAb J) calm flat hz hy
      exact near_both g1 g2 (by linarith)
    · have test' := new hx'
      exact ⟨A J,50 * (R J : Time),256 * (R J : Time),by linarith,by linarith,
        pair (A J) _ _ le_rfl (by linarith) calm
          (fun y₀ hy t ht e c y q k => test'.calm hd hd1 (mem_sitesIn.2 hy) ht k) flat⟩

end TetrominoDeposition.Mix
