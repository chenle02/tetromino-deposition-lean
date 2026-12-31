/- Le Chen. Rough contacts from the bond tests and a redraw at each fixed launch time.
`RedrawAtTime` is a special case of the counted form of L:fixed-redraw. Book, Chapter 15. -/
module

public import TetrominoDeposition.Cell.SpatialTests
public import TetrominoDeposition.Cell.ContactCounts

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply Competition

universe u

/-- The counted redraw at a fixed launch time s and price a, for tests at the sites next
to the counted one. The test T j l is a set of fields that reads the box of radius R = 2^l
about j, after the cut, and is empty for R below c₀h. The tests are chosen before the
clock space. The constants precede the times, the distance, the price and the allowance.
-/
def RedrawAtTime (α : unitInterval) : Prop :=
  ∀ om : ℝ, 0 < om → om < 1 → ∀ c₀ C₀ c₁ : ℝ, 0 < c₀ → 0 < C₀ → 0 < c₁ →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ s t : Time, 0 < s → s ≤ t → ∀ n : ℕ, 1 ≤ n → ∀ (a : ℤ) (h : ℝ), 1 ≤ h →
    ∀ T : ℤ → ℕ → Set ClockField,
      (∀ j l, (2:ℝ)^l < c₀ * h → T j l = ∅) →
      (∀ j l, IsLocal (box s ((2:Time)^l) j (256 * 2^l)) (T j l)) →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
        (∀ j l, P.real {ω | fieldOf (N ω) (M ω) ∈ T j l} ≤
          C₀ * Real.exp (-(c₁ * ((2:ℝ)^l)^(1 - om)))) →
        ∑' i : ℤ, P {ω | Contact (N ω) (marks (M ω)) t s n a h ∧
            ((best (N ω) (marks (M ω)) t n a - h : ℝ) : WithBot ℝ) ≤
              total (N ω) (marks (M ω)) t s n a i ∧
            ∃ j, |j - i| ≤ 1 ∧ ∃ l, fieldOf (N ω) (M ω) ∈ T j l} ≤
          ∑' l : ℕ, (if c₀ * h ≤ 2^l then
            ENNReal.ofReal (C * Real.exp (-(c * ((2:ℝ)^l)^(1 - om)))) *
              countAt P N M t n a (C * 2^l) s else 0)

namespace Competition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {s t : Time}

lemma countAt_mono (h : MarkedClocks α P N M) (hst : s ≤ t) (y a : ℤ) {c c' : ℝ} (hc : c ≤ c') :
    countAt P N M t y a c s ≤ countAt P N M t y a c' s := by
  refine lintegral_mono_ae ?_
  filter_upwards [search_event h.1] with ω hω
  have hsub : ∀ {x : WithBot ℝ}, ((best (N ω) (marks (M ω)) t y a - c : ℝ) : WithBot ℝ) ≤ x →
      ((best (N ω) (marks (M ω)) t y a - c' : ℝ) : WithBot ℝ) ≤ x := fun hx =>
    (WithBot.coe_le_coe.mpr (by linarith)).trans hx
  by_cases hC : ω ∈ {ω | Contact (N ω) (marks (M ω)) t s y a c}
  · have hC' : ω ∈ {ω | Contact (N ω) (marks (M ω)) t s y a c'} := ⟨hsub hC.1, hsub hC.2⟩
    rw [indicator_of_mem hC, indicator_of_mem hC']
    exact Nat.cast_le.mpr (ncard_le_ncard (fun i hi => hsub hi)
      (near_finite hω.1 hst (marks (M ω)) y a c'))
  · rw [indicator_of_notMem hC]
    exact bot_le

/-- On a contact the cut is counted, so the count is at least one. -/
lemma contact_le_count (h : MarkedClocks α P N M) (hst : s ≤ t) (y : ℤ) (hy : 1 ≤ y) (a : ℤ)
    (c : ℝ) : P {ω | Contact (N ω) (marks (M ω)) t s y a c} ≤ countAt P N M t y a c s := by
  have he : P {ω | Contact (N ω) (marks (M ω)) t s y a c} =
      ∫⁻ ω, eventInd (fun Z k h => Near Z k h c) N M t y a s ω ∂P := by
    rw [event_prob (near_local c) h hst y hy a]
    refine (measure_congr ?_).symm
    filter_upwards [search_event h.1] with ω hω
    exact near_contact hω.1 hst _ _ _ _
  rw [he]
  refine lintegral_mono_ae ?_
  filter_upwards [search_event h.1] with ω hω
  by_cases hC : Contact (N ω) (marks (M ω)) t s y a c
  · rw [indicator_of_mem (show ω ∈ {ω | Contact (N ω) (marks (M ω)) t s y a c} from hC)]
    refine (indicator_le_self' (fun _ _ => bot_le) ω).trans ?_
    have hf := near_finite hω.1 hst (marks (M ω)) y a c
    have h1 : 1 ≤ near (N ω) (marks (M ω)) t s y a c :=
      Nat.one_le_iff_ne_zero.mpr fun h0 =>
        ((ncard_eq_zero hf).mp h0).subset (show cut (N ω) (marks (M ω)) t s y a ∈ _ from hC.1)
    change (1:ℝ≥0∞) ≤ _
    exact_mod_cast h1
  · refine le_trans (le_of_eq (indicator_of_notMem (fun hx => hC ?_) _)) bot_le
    exact (near_contact hω.1 hst (marks (M ω)) y a c).mp hx

/-- Step 2: a rough level z ≥ 2 leaves a failed bond next to a counted site.
The bonds at the cut are charged to the cut. -/
lemma rough_site {n : Counts} {b : Marks} {y a : ℤ} {z : ℝ} (hz : 0 ≤ z)
    (hC : Contact n b t s y a (8*z)) (hi : ∃ i : ℤ, total n b t s y a i =
      ((best n b t y a : ℝ) : WithBot ℝ) ∧ z < 1 + bonds n b t s y a i) :
    ∃ i, ((best n b t y a - 8*z : ℝ) : WithBot ℝ) ≤ total n b t s y a i ∧
      ∃ j, |j - i| ≤ 1 ∧ z - 1 < |rest n b s (j+1) - rest n b s j| := by
  obtain ⟨i, hi, hb⟩ := hi
  have hin : ((best n b t y a - 8*z : ℝ) : WithBot ℝ) ≤ total n b t s y a i := by
    rw [hi]; exact WithBot.coe_le_coe.mpr (by linarith)
  have hb' : z - 1 < bonds n b t s y a i := by linarith
  simp only [bonds, lt_max_iff] at hb'
  rcases hb' with (h | h) | (h | h)
  · exact ⟨i, hin, i-1, by simp, by rwa [sub_add_cancel]⟩
  · exact ⟨i, hin, i, by simp, h⟩
  · exact ⟨_, hC.1, _, by simp, h⟩
  · refine ⟨_, hC.1, cut n b t s y a + 1, by simp, ?_⟩
    rwa [add_assoc, one_add_one_eq_two]

end Competition

/-- Steps 2, 4 and 5: the `RoughContacts` from the bond tests and `RedrawAtTime`. The constants do
not depend on the order p. -/
theorem roughContacts_of_redraw (α : unitInterval) (hB : BondTests.{u} α)
    (hR : RedrawAtTime.{u} α) : RoughContacts.{u} α := by
  intro om h0 h1
  obtain ⟨C₀, hC₀, HB⟩ := hB om h0 h1
  obtain ⟨C', c', hC', hc', HR⟩ := hR om h0 h1 (1/16) C₀ 1 (by norm_num) hC₀ one_pos
  let c := min c' (1/2)
  let C := max C' 8
  have hc : 0 < c := lt_min hc' (by norm_num)
  have hc2 : c ≤ 1/2 := min_le_right _ _
  have hC8 : 8 ≤ C := le_max_right _ _
  refine ⟨c, fun _ => C, hc, ?_⟩
  intro Ω _ P _ N M hm t _ n hn p m
  have hny : (1:ℤ) ≤ n := by exact_mod_cast hn
  let e : ℕ → ℝ≥0∞ := fun l => if c * 2^m ≤ 2^l then
    ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1 - om)))) else 0
  have hrhs : ENNReal.ofReal C * ∑' l : ℕ, (if c * 2^m ≤ 2^l then
      ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1 - om)))) *
        contactCount P N M t n p (C * 2^l) else 0) =
      ∑' l, e l * contactCount P N M t n p (C * 2^l) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    simp only [e]
    split_ifs
    · rw [mul_assoc]
    · simp
  rw [hrhs]
  refine integrate_counts hm t n hny p _ e (fun l => C * 2^l) fun a s hs => ?_
  have hs0 : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
  have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · -- step 5: level zero uses only the contact
    have he : 1 ≤ e 0 := by
      have hx : c * 2^0 ≤ (2:ℝ)^0 := by simp only [pow_zero]; linarith
      simp only [e, hx, ite_true]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := Real.add_one_le_exp (-c * (2:ℝ)^(((0:ℕ):ℝ) * (1 - om)))
      simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one] at h2 ⊢
      nlinarith
    calc P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a (8 * 2^0) ∧
            ∃ i : ℤ, total (N ω) (marks (M ω)) t s.toNNReal n a i =
                ((best (N ω) (marks (M ω)) t n a : ℝ) : WithBot ℝ) ∧
              2^0 < 1 + bonds (N ω) (marks (M ω)) t s.toNNReal n a i}
        ≤ P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a (8 * 2^0)} :=
          measure_mono fun ω hω => hω.1
      _ ≤ countAt P N M t n a (8 * 2^0) s.toNNReal := contact_le_count hm hst n hny a _
      _ ≤ countAt P N M t n a (C * 2^0) s.toNNReal := countAt_mono hm hst n a (by simpa using hC8)
      _ ≤ e 0 * countAt P N M t n a (C * 2^0) s.toNNReal := le_mul_of_one_le_left' he
      _ ≤ _ := le_tsum (fun l => e l * countAt P N M t n a (C * 2^l) s.toNNReal) 0
  · -- step 4: levels z ≥ 2, with x = z - 2
    have hz : (2:ℝ) ≤ 2^m := by
      calc (2:ℝ) = 2^1 := (pow_one _).symm
        _ ≤ 2^m := pow_le_pow_right₀ one_le_two hmpos
    choose T hemp hloc hT using fun j : ℤ => HB s.toNNReal j (2^m - 2) (by linarith)
    have hcov := fun j => (hT j Ω P N M hm).1
    have key := HR s.toNNReal t hs0 hst n hn a (8 * 2^m) (by linarith) T
      (fun j l hl => hemp j l (by linarith)) hloc Ω P N M hm
      (fun j l => by simpa only [one_mul] using (hT j Ω P N M hm).2 l)
    calc P {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a (8 * 2^m) ∧
            ∃ i : ℤ, total (N ω) (marks (M ω)) t s.toNNReal n a i =
                ((best (N ω) (marks (M ω)) t n a : ℝ) : WithBot ℝ) ∧
              2^m < 1 + bonds (N ω) (marks (M ω)) t s.toNNReal n a i}
        ≤ P (⋃ i : ℤ, {ω | Contact (N ω) (marks (M ω)) t s.toNNReal n a (8 * 2^m) ∧
            ((best (N ω) (marks (M ω)) t n a - 8 * 2^m : ℝ) : WithBot ℝ) ≤
              total (N ω) (marks (M ω)) t s.toNNReal n a i ∧
            ∃ j, |j - i| ≤ 1 ∧ ∃ l, fieldOf (N ω) (M ω) ∈ T j l}) := by
          refine measure_mono_ae ?_
          filter_upwards [ae_all_iff.mpr hcov] with ω hω hg
          obtain ⟨i, h2, j, h3, h4⟩ := rough_site (by linarith) hg.1 hg.2
          exact mem_iUnion.mpr ⟨i, hg.1, h2, j, h3, hω j (by linarith)⟩
      _ ≤ _ := measure_iUnion_le _
      _ ≤ _ := key
      _ ≤ _ := by
          refine tsum_le_tsum fun l => ?_
          split_ifs with hl
          · have hx : c * 2^m ≤ (2:ℝ)^l := by nlinarith
            simp only [e, hx, ite_true]
            refine mul_le_mul' ?_ (countAt_mono hm hst n a
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            rw [← ENNReal.ofReal_mul (by linarith)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hp : (2:ℝ)^((l:ℝ) * (1 - om)) = ((2:ℝ)^l)^(1 - om) := by
              rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
            rw [hp]
            refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
              (by linarith)
            have := mul_le_mul_of_nonneg_right (min_le_left c' (1/2))
              (Real.rpow_nonneg (show (0:ℝ) ≤ 2^l by positivity) (1 - om))
            simp only [c]; linarith
          · exact bot_le

/-- `RoughContacts` from the local cover and the redraw. -/
theorem roughContacts_of_cover (α : unitInterval) (hA : LocalCover.{u} α)
    (hR : RedrawAtTime.{u} α) : RoughContacts.{u} α :=
  roughContacts_of_redraw α (bondTests_of_cover α hA) hR

end TetrominoDeposition.Cell
