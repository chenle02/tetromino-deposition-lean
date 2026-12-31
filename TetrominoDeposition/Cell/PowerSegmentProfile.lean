/-
Le Chen. L:power-segment, the test on the earlier profile (Chapter 15): the local cover at
every site within 296 r of i, with each scale rounded upwards to the first 2^J r. Every
rounded test keeps the whole first scale in its exponent.
-/
module

public import TetrominoDeposition.Cell.PowerSegmentScales
public import TetrominoDeposition.Cell.PowerSegmentTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply

universe u

namespace Traced

/-- The height at rest is the flat height. -/
lemma rest_flat {n : Counts} (hn : good n) (m : Marks) (s : Time) (z : ℤ) :
    rest n m s z = flow realStep n m 0 (initialLine 0) s z := by
  have h := run_score hn m (zero_le (a := s)) z 0
  rw [zero_mul, sub_zero] at h
  rw [h]; rfl

/-- The profile at time t − r, covered at the radii 2^J r. -/
theorem profile_cover {α : unitInterval} (hL : LocalCover.{u} α) :
    ∃ D : ℝ, 0 < D ∧ ∀ om : ℝ, 0 < om → om < 1 → ∃ C₁ c₁ : ℝ, 1 ≤ C₁ ∧ 0 < c₁ ∧
      ∀ t r : Time, 1 ≤ r → r ≤ t → ∀ (i : ℤ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ G : ℕ → Set ClockField,
        (∀ J, IsLocal (box t (C₁ * ((2:ℝ)^J * r)).toNNReal i (C₁ * ((2:ℝ)^J * r))) (G J)) ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
          (∀ᵐ ω ∂P, (∃ z : ℤ, |(z:ℝ) - i| ≤ 296 * r ∧ ε * r <
              |flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (t-r) z -
                flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (t-r) i|) →
            ∃ J, fieldOf (N ω) (B ω) ∈ G J) ∧
          ∀ J, P.real {ω | fieldOf (N ω) (B ω) ∈ G J} ≤
            C₁ * (1 + (2:ℝ)^J * r)^C₁ *
              Real.exp (-(c₁ * ε^(D+1) * (r + ((2:ℝ)^J * r)^(1 - om)))) := by
  classical
  obtain ⟨D, hD, hL⟩ := hL
  refine ⟨D, hD, fun om hom hom1 => ?_⟩
  obtain ⟨A, C, c, hA, hC, hc, hL⟩ := hL om hom hom1
  have hA1 : 0 < A - 1 := by linarith
  let C₁ := C + 297 + 592 * C * (1 + 1 / (A - 1))
  let c₁ := c / (4 * (592:ℝ)^D)
  have hK : 0 ≤ 592 * C * (1 + 1 / (A - 1)) := by positivity
  have hC₁ : 1 ≤ C₁ := by simp only [C₁]; linarith
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨C₁, c₁, hC₁, hc₁, ?_⟩
  intro t r hr hrt i ε hε hε1
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0:ℝ) < r := by linarith
  let b := ε / 592
  let x := ε * r / 2
  have hb : 0 < b := by positivity
  have hb1 : b ≤ 1 := by simp only [b]; linarith
  have hx : 0 ≤ x := by positivity
  let base : Bool → ℕ → ℤ := fun σ d => if σ then i else i - ((d+1 : ℕ) : ℤ)
  let S : ℕ → ℕ → ℝ := fun d j => (((d+1 : ℕ) : ℝ) + x) * A^j
  have key : ∀ (σ : Bool) (d : ℕ), ∃ F : ℕ → Set ClockField,
      (∀ j, IsLocal (box (t-r) (C * S d j).toNNReal (base σ d) (C * S d j)) (F j)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
        (∀ᵐ ω ∂P, b * ((d+1 : ℕ) : ℝ) + x <
            |rest (N ω) (marks (B ω)) (t-r) (base σ d + ((d+1 : ℕ) : ℤ)) -
              rest (N ω) (marks (B ω)) (t-r) (base σ d)| →
          ∃ j, fieldOf (N ω) (B ω) ∈ F j) ∧
        ∀ j, P.real {ω | fieldOf (N ω) (B ω) ∈ F j} ≤
          C * (1 + S d j)^C * Real.exp (-(c * b^D * S d j * A^(-((j:ℝ) * om)))) :=
    fun σ d => hL (t-r) (base σ d) (d+1) (Nat.succ_pos d) b x hb hb1 hx
  choose F hFloc hFprob using key
  let N₀ := ⌊296 * (r:ℝ)⌋₊
  have hN₀ : (N₀:ℝ) ≤ 296 * r := Nat.floor_le (by positivity)
  have hS0 : ∀ d j, 0 < S d j := fun d j => by
    have : (0:ℝ) < ((d+1 : ℕ) : ℝ) := by positivity
    simp only [S]; positivity
  have ex : ∀ d j, ∃ J : ℕ, S d j ≤ (2:ℝ)^J * r := fun d j => by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (S d j / r) (one_lt_two : (1:ℝ) < 2)
    exact ⟨J, ((div_lt_iff₀ r0).mp hJ).le⟩
  let lvl : ℕ → ℕ → ℕ := fun d j => Nat.find (ex d j)
  let G : ℕ → Set ClockField := fun J =>
    ⋃ q : {q : Bool × ℕ × ℕ // q.2.1 < N₀ ∧ lvl q.2.1 q.2.2 = J}, F q.1.1 q.1.2.1 q.1.2.2
  have hR : ∀ J : ℕ, (r:ℝ) ≤ (2:ℝ)^J * r := fun J => by
    have : (1:ℝ) ≤ (2:ℝ)^J := one_le_pow₀ one_le_two
    nlinarith
  refine ⟨G, fun J => ?_, ?_⟩
  · -- locality
    refine IsLocal.iUnion fun q => ?_
    obtain ⟨⟨σ, d, j⟩, hd, hl⟩ := q
    have hS : S d j ≤ (2:ℝ)^J * r := hl ▸ Nat.find_spec (ex d j)
    have hRJ := hR J
    have hCS : 0 ≤ C * S d j := by have := hS0 d j; positivity
    have hd' : ((d+1 : ℕ) : ℝ) ≤ 296 * r := by
      have : ((d+1 : ℕ) : ℝ) ≤ N₀ := by exact_mod_cast hd
      linarith
    have hCR : C * S d j + 297 * r ≤ C₁ * ((2:ℝ)^J * r) := by
      have : C * S d j ≤ C * ((2:ℝ)^J * r) := mul_le_mul_of_nonneg_left hS hC.le
      have h2 : 0 ≤ (2:ℝ)^J * r := by linarith
      simp only [C₁]
      nlinarith [mul_nonneg hK h2]
    refine (hFloc σ d j).mono (box_shift (i := i) ?_ ?_)
    · rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hCS,
        Real.coe_toNNReal _ (by linarith)]
      linarith
    · have hbase : |((base σ d : ℤ) : ℝ) - i| ≤ 296 * r := by
        cases σ
        · simp only [base, Bool.false_eq_true, ite_false]
          push_cast
          rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
          exact_mod_cast hd'
        · simp only [base, ite_true, sub_self, abs_zero]
          positivity
      linarith
  intro Ω _ P _ N B h
  refine ⟨?_, fun J => ?_⟩
  · -- the cover
    have hall : ∀ᵐ ω ∂P, ∀ (σ : Bool) (d : ℕ), b * ((d+1 : ℕ) : ℝ) + x <
        |rest (N ω) (marks (B ω)) (t-r) (base σ d + ((d+1 : ℕ) : ℤ)) -
          rest (N ω) (marks (B ω)) (t-r) (base σ d)| →
        ∃ j, fieldOf (N ω) (B ω) ∈ F σ d j := by
      rw [ae_all_iff]; intro σ
      rw [ae_all_iff]; intro d
      exact (hFprob σ d Ω P N B h).1
    filter_upwards [(depth_and_good h.1).2, hall] with ω hn ha ⟨z, hz, hbig⟩
    have hzi : z ≠ i := by
      rintro rfl
      rw [sub_self, abs_zero] at hbig
      nlinarith
    have fin : ∀ (σ : Bool) (d : ℕ), ((d+1 : ℕ) : ℝ) ≤ 296 * r →
        ε * r < |rest (N ω) (marks (B ω)) (t-r) (base σ d + ((d+1 : ℕ) : ℤ)) -
          rest (N ω) (marks (B ω)) (t-r) (base σ d)| → ∃ J, fieldOf (N ω) (B ω) ∈ G J := by
      intro σ d hd hgap
      have hlt : b * ((d+1 : ℕ) : ℝ) + x < _ := lt_of_le_of_lt ?_ hgap
      · obtain ⟨j, hj⟩ := ha σ d hlt
        have hdN : d < N₀ := by
          have : d + 1 ≤ N₀ := Nat.le_floor hd
          omega
        exact ⟨lvl d j, mem_iUnion.2 ⟨⟨(σ, d, j), hdN, rfl⟩, hj⟩⟩
      · simp only [b, x]
        have : ε / 592 * ((d+1 : ℕ) : ℝ) ≤ ε / 592 * (296 * r) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
        linarith
    rcases lt_or_gt_of_ne hzi with hlt | hgt
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, i - z = ((d+1 : ℕ) : ℤ) := ⟨(i - z - 1).toNat, by omega⟩
      have hb₁ : base false d = z := by
        simp only [base, Bool.false_eq_true, ite_false]; omega
      have hb₂ : base false d + ((d+1 : ℕ) : ℤ) = i := by rw [hb₁]; omega
      refine fin false d ?_ ?_
      · have e : ((d+1 : ℕ) : ℝ) = (i:ℝ) - z := by
          have : ((i - z : ℤ) : ℝ) = (((d+1 : ℕ) : ℤ) : ℝ) := by rw [hd]
          push_cast at this ⊢
          linarith
        rw [e]
        have := neg_le_abs ((z:ℝ) - i)
        linarith
      · rw [hb₂, hb₁, rest_flat hn, rest_flat hn, abs_sub_comm]
        exact hbig
    · obtain ⟨d, hd⟩ : ∃ d : ℕ, z - i = ((d+1 : ℕ) : ℤ) := ⟨(z - i - 1).toNat, by omega⟩
      have hb₁ : base true d = i := by simp only [base, ite_true]
      have hb₂ : base true d + ((d+1 : ℕ) : ℤ) = z := by rw [hb₁]; omega
      refine fin true d ?_ ?_
      · have e : ((d+1 : ℕ) : ℝ) = (z:ℝ) - i := by
          have : ((z - i : ℤ) : ℝ) = (((d+1 : ℕ) : ℤ) : ℝ) := by rw [hd]
          push_cast at this ⊢
          linarith
        rw [e]
        have := le_abs_self ((z:ℝ) - i)
        linarith
      · rw [hb₂, hb₁, rest_flat hn, rest_flat hn]
        exact hbig
  · -- the probability at one radius
    let Rj : ℝ := (2:ℝ)^J * r
    have hRr : (r:ℝ) ≤ Rj := hR J
    have hR0 : 0 < Rj := by linarith
    have hR1 : 1 ≤ Rj := by linarith
    let NJ := ⌊Rj / (A - 1)⌋₊ + 1
    let qJ : ℝ := C * (1 + Rj)^C * Real.exp (-(c₁ * ε^(D+1) * (r + Rj^(1 - om))))
    have hq0 : 0 ≤ qJ := by positivity
    let I : Finset (Bool × ℕ × ℕ) := Finset.univ ×ˢ Finset.range N₀ ×ˢ Finset.range NJ
    let E : Bool × ℕ × ℕ → Set Ω := fun q =>
      {ω | lvl q.2.1 q.2.2 = J ∧ fieldOf (N ω) (B ω) ∈ F q.1 q.2.1 q.2.2}
    have hsub : {ω | fieldOf (N ω) (B ω) ∈ G J} ⊆ ⋃ q ∈ I, E q := by
      intro ω hω
      obtain ⟨⟨⟨σ, d, j⟩, hd, hl⟩, hj⟩ := mem_iUnion.1 hω
      have hS : S d j ≤ Rj := by
        have h' := Nat.find_spec (ex d j)
        rwa [show Nat.find (ex d j) = J from hl] at h'
      have hm : (1:ℝ) ≤ ((d+1 : ℕ) : ℝ) + x := by
        have : (1:ℝ) ≤ ((d+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
        linarith
      have hj' : j ≤ ⌊Rj / (A - 1)⌋₊ := Nat.le_floor (level_count hm hA hS)
      refine mem_iUnion₂.2 ⟨(σ, d, j), ?_, hl, hj⟩
      simp only [I, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      exact ⟨hd, by omega⟩
    have hE : ∀ q ∈ I, P.real (E q) ≤ qJ := by
      rintro ⟨σ, d, j⟩ -
      by_cases hl : lvl d j = J
      · have hS : S d j ≤ Rj := by
          have h' := Nat.find_spec (ex d j)
          rwa [show Nat.find (ex d j) = J from hl] at h'
        have hm : (1:ℝ) ≤ ((d+1 : ℕ) : ℝ) + x := by
          have : (1:ℝ) ≤ ((d+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
          linarith
        have hmx : ε * r / 2 ≤ ((d+1 : ℕ) : ℝ) + x := by
          have : (0:ℝ) ≤ ((d+1 : ℕ) : ℝ) := by positivity
          simp only [x]; linarith
        have hlow : ε / 2 * Rj ≤ S d j := by
          cases J with
          | zero =>
            have ha : (1:ℝ) ≤ A^j := one_le_pow₀ hA.le
            have : ((d+1 : ℕ) : ℝ) + x ≤ S d j := by
              simp only [S]; nlinarith
            simp only [Rj, pow_zero, one_mul]
            linarith
          | succ J' =>
            have hmin : ¬ S d j ≤ (2:ℝ)^J' * r :=
              Nat.find_min (ex d j) (by rw [show Nat.find (ex d j) = J' + 1 from hl]; omega)
            rw [not_le] at hmin
            have e : Rj = 2 * ((2:ℝ)^J' * r) := by simp only [Rj]; ring
            rw [e]
            nlinarith
        have hexp := level_exponent (j := j) hm hmx hε hε1 hA hom hom1 hR0 hlow
        refine (measureReal_mono (show E (σ, d, j) ⊆ {ω | fieldOf (N ω) (B ω) ∈ F σ d j} from
          fun ω hω => hω.2) (measure_ne_top _ _)).trans (((hFprob σ d Ω P N B h).2 j).trans ?_)
        have hbD : b^D = ε^D / (592:ℝ)^D := Real.div_rpow hε.le (by norm_num) D
        have hεD : ε^(D+1) = ε^D * ε := Real.rpow_add_one hε.ne' D
        have hεp : 0 < ε^D := Real.rpow_pos_of_pos hε D
        have h5 : (0:ℝ) < (592:ℝ)^D := Real.rpow_pos_of_pos (by norm_num) D
        have e₁ : c₁ * ε^(D+1) * (r + Rj^(1 - om)) =
            c * b^D * (ε / 4 * (r + Rj^(1 - om))) := by
          rw [hbD, hεD]; simp only [c₁]; field_simp
        have e₂ : c₁ * ε^(D+1) * (r + Rj^(1 - om)) ≤ c * b^D * S d j * A^(-((j:ℝ) * om)) := by
          rw [e₁, mul_assoc (c * b^D)]
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
        have e₃ : (1 + S d j)^C ≤ (1 + Rj)^C :=
          Real.rpow_le_rpow (by have := hS0 d j; linarith) (by linarith) hC.le
        simp only [qJ]
        gcongr
      · have : E (σ, d, j) = ∅ := by
          ext ω; simp only [E, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          exact fun g => absurd g hl
        rw [this, measureReal_empty]
        exact hq0
    have hcard : (I.card : ℝ) = 2 * N₀ * NJ := by
      simp only [I, Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_range]
      push_cast; ring
    have hNJ : (NJ:ℝ) ≤ Rj / (A - 1) + 1 := by
      simp only [NJ]; push_cast
      have := Nat.floor_le (show 0 ≤ Rj / (A - 1) by positivity)
      linarith
    have hsum : P.real (⋃ q ∈ I, E q) ≤ I.card * qJ :=
      (measureReal_biUnion_finset_le I E).trans
        ((Finset.sum_le_sum hE).trans (by rw [Finset.sum_const, nsmul_eq_mul]))
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hsum.trans ?_)
    rw [hcard]
    -- 2 N₀ NJ C (1 + R)^C ≤ C₁ (1 + R)^C₁
    have hpow : (1 + Rj)^C * (1 + Rj)^(2:ℝ) ≤ (1 + Rj)^C₁ := by
      rw [← Real.rpow_add (by linarith)]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      simp only [C₁]; linarith
    rw [Real.rpow_two] at hpow
    have hcnt : 2 * (N₀:ℝ) * NJ ≤ 592 * (1 + 1 / (A - 1)) * (1 + Rj)^2 := by
      have h1 : (N₀:ℝ) ≤ 296 * Rj := by linarith
      have h2 : Rj / (A - 1) + 1 ≤ (1 + 1 / (A - 1)) * (1 + Rj) := by
        have : Rj / (A - 1) = Rj * (1 / (A - 1)) := by ring
        rw [this]
        have : 0 ≤ 1 / (A - 1) := by positivity
        nlinarith
      have h3 : (0:ℝ) ≤ N₀ := by positivity
      have h4 : (0:ℝ) ≤ NJ := by positivity
      have h5 : 0 ≤ 1 + 1 / (A - 1) := by positivity
      have h6 : (NJ:ℝ) ≤ (1 + 1 / (A - 1)) * (1 + Rj) := hNJ.trans h2
      calc 2 * (N₀:ℝ) * NJ ≤ 2 * (296 * Rj) * ((1 + 1 / (A - 1)) * (1 + Rj)) := by gcongr
        _ ≤ 592 * (1 + 1 / (A - 1)) * (1 + Rj)^2 := by nlinarith [mul_nonneg h5 hR0.le]
    have hexp0 : 0 < Real.exp (-(c₁ * ε^(D+1) * (r + Rj^(1 - om)))) := Real.exp_pos _
    have hpC : 0 < (1 + Rj)^C := Real.rpow_pos_of_pos (by linarith) C
    have hK' : 592 * C * (1 + 1 / (A - 1)) ≤ C₁ := by simp only [C₁]; linarith
    simp only [qJ]
    calc 2 * (N₀:ℝ) * NJ * (C * (1 + Rj)^C * Real.exp (-(c₁ * ε^(D+1) * (r + Rj^(1 - om)))))
        ≤ 592 * (1 + 1 / (A - 1)) * (1 + Rj)^2 *
            (C * (1 + Rj)^C * Real.exp (-(c₁ * ε^(D+1) * (r + Rj^(1 - om))))) := by gcongr
      _ = 592 * C * (1 + 1 / (A - 1)) * ((1 + Rj)^C * (1 + Rj)^2) *
            Real.exp (-(c₁ * ε^(D+1) * (r + Rj^(1 - om)))) := by ring
      _ ≤ C₁ * (1 + Rj)^C₁ * Real.exp (-(c₁ * ε^(D+1) * (r + Rj^(1 - om)))) := by gcongr

end Traced

end TetrominoDeposition.Cell
