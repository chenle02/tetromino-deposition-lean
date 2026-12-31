/-
Le Chen. T:sh-order. Integrated cost of a successful replacement. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.MarkCost
public import TetrominoDeposition.Sh.Contacts.Expect

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {n : Counts} {A B : Sources}

/-- Union of the cuts retained at any one of the L+1 integer allowances. -/
def chargedCuts (n : Counts) (t : Time) (A B : Sources) (a : ℤ) (L : ℕ) (R : ℝ) : Set ℝ :=
  {r | ∃ i : ℤ, 0 ≤ i ∧ i ≤ (L : ℤ) ∧ r ∈ markedCuts n t A B a i R}

/-- On a retained cut pay the whole power of the new contact time. -/
def charge (n : Counts) (t : Time) (A B : Sources) (a : ℤ) (L : ℕ) (R : ℝ)
    (k : ℕ) (X r : ℝ) : ℝ≥0∞ :=
  (chargedCuts n t A B a L R).indicator (fun _ => contactTime n t A B X ^ k) r

/-- An overlap of several allowances costs only one mark. This estimate
uses neither a measurable choice of i nor measurability of the cuts. -/
lemma chargedCuts_sum (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hA : A ≠ []) (hB : B ≠ []) (t : Time) (L : ℕ) (R : ℝ) :
    ∑' a, volume (chargedCuts n t A B a L R) ≤
      ENNReal.ofReal ((2 * (L : ℝ) + 1) * R * (1 + L)) := by
  let I := Finset.Icc (0 : ℤ) L
  have hcard : I.card = L + 1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ ∑' a, ∑ i ∈ I, volume (markedCuts n t A B a i R) := by
      refine tsum_le_tsum fun a => (measure_mono ?_).trans
        (measure_biUnion_finset_le I (fun i => markedCuts n t A B a i R))
      rintro r ⟨i,hi,hi',hr⟩
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi,hi'⟩, hr⟩
    _ = ∑ i ∈ I, ∑' a, volume (markedCuts n t A B a i R) :=
      Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ ≤ ∑ _i ∈ I, ENNReal.ofReal (2 * (L : ℝ) + 1) * ENNReal.ofReal R := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi₀,hiL⟩ := Finset.mem_Icc.mp hi
      have hi' : (i : ℝ) ≤ L := by exact_mod_cast hiL
      exact (markedCuts_sum hp hs hn hA hB t hi₀ R).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith only [hi'])) _)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, ← ENNReal.ofReal_natCast,
        mul_comm ((2 * (L : ℝ) + 1) * R), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one, add_comm (L : ℝ)]

lemma chargedCuts_reader (t : Time) (A B : Sources) (a : ℤ) (L : ℕ) (R : ℝ)
    (readMark : ∀ i : ℤ, ∃ E : Set (Counts × ℝ), MeasurableSet E ∧
      ∀ n, good n → ∀ r, (n,r) ∈ E ↔ r ∈ markedCuts n t A B a i R) :
    ∃ E : Set (Counts × ℝ), MeasurableSet E ∧
      ∀ n, good n → ∀ r, (n,r) ∈ E ↔ r ∈ chargedCuts n t A B a L R := by
  choose E mE hE using readMark
  refine ⟨⋃ i ∈ Finset.Icc (0 : ℤ) L, E i,
    Finset.measurableSet_biUnion _ fun i _ => mE i, fun n hn r => ?_⟩
  constructor
  · intro h
    obtain ⟨i,hi,hr⟩ := mem_iUnion₂.mp h
    obtain ⟨hi₀,hiL⟩ := Finset.mem_Icc.mp hi
    exact ⟨i,hi₀,hiL,(hE i n hn r).mp hr⟩
  · rintro ⟨i,hi,hi',hr⟩
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_Icc.mpr ⟨hi,hi'⟩,(hE i n hn r).mpr hr⟩

lemma charge_reader (hp : PathMaxima) (hs : ScoreMaxima)
    (t : Time) (A B : Sources) (a : ℤ) (L : ℕ) (R : ℝ) (k : ℕ) (X : ℝ)
    (readMark : ∀ i : ℤ, ∃ E : Set (Counts × ℝ), MeasurableSet E ∧
      ∀ n, good n → ∀ r, (n,r) ∈ E ↔ r ∈ markedCuts n t A B a i R) :
    ∃ f : Counts × ℝ → ℝ≥0∞, Measurable f ∧
      ∀ n, good n → ∀ r, f (n,r) = charge n t A B a L R k X r := by
  obtain ⟨E,mE,hE⟩ := chargedCuts_reader t A B a L R readMark
  obtain ⟨g,mg,hg⟩ := earlier_reader hp hs t A B X
  have m : Measurable (fun z : Counts × ℝ => (z.1,(0 : Time))) :=
    measurable_fst.prodMk measurable_const
  refine ⟨E.indicator (fun z => g (z.1,0) ^ k), ((mg.comp m).pow_const k).indicator mE,
    fun n hn r => ?_⟩
  unfold charge
  by_cases hr : (n,r) ∈ E
  · rw [indicator_of_mem hr, indicator_of_mem ((hE n hn r).mp hr), hg n hn 0, earlier_zero]
  · rw [indicator_of_notMem hr, indicator_of_notMem (mt (hE n hn r).mpr hr)]

/-- Charge on each good record, summed over all integer prices. -/
lemma charge_sum (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hA : A ≠ []) (hB : B ≠ []) (t : Time) (L : ℕ) (R : ℝ) (k : ℕ) (X : ℝ)
    (readMark : ∀ a i : ℤ, ∃ E : Set (Counts × ℝ), MeasurableSet E ∧
      ∀ n, good n → ∀ r, (n,r) ∈ E ↔ r ∈ markedCuts n t A B a i R) :
    ∑' a, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), charge n t A B a L R k X r ≤
      ENNReal.ofReal ((2 * (L : ℝ) + 1) * R * (1 + L)) * contactTime n t A B X ^ k := by
  calc
    _ ≤ ∑' a, contactTime n t A B X ^ k * volume (chargedCuts n t A B a L R) := by
      refine tsum_le_tsum fun a => ?_
      obtain ⟨E,mE,hE⟩ := chargedCuts_reader t A B a L R (readMark a)
      have m : MeasurableSet (chargedCuts n t A B a L R) := by
        rw [show chargedCuts n t A B a L R = Prod.mk n ⁻¹' E from
          Set.ext fun r => (hE n hn r).symm]
        exact measurable_prodMk_left mE
      unfold charge
      rw [lintegral_indicator_const m]
      exact mul_le_mul_right (Measure.restrict_le_self _) _
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, mul_comm]
      exact mul_le_mul_left (chargedCuts_sum hp hs hn hA hB t L R) _

/-- Tonelli over all prices and observation times. The power at a mark
contains every price on the new record, and k may be zero. -/
lemma charge_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (hA : A ≠ []) (hB : B ≠ []) (t : Time) (L : ℕ) (R : ℝ) (k : ℕ) (X : ℝ)
    (readMark : ∀ a i : ℤ, ∃ E : Set (Counts × ℝ), MeasurableSet E ∧
      ∀ n, good n → ∀ r, (n,r) ∈ E ↔ r ∈ markedCuts n t A B a i R) :
    ∑' a, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), ∫⁻ ω, charge (N ω) t A B a L R k X r ∂P ≤
      ENNReal.ofReal ((2 * (L : ℝ) + 1) * R * (1 + L)) * moment P N t A B k X := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let f := fun (a : ℤ) (ω : Ω) (r : ℝ) => charge (N ω) t A B a L R k X r
  have hm (a : ℤ) : AEMeasurable (Function.uncurry (f a)) (P.prod μ) := by
    obtain ⟨g,mg,hg⟩ := charge_reader hp hs t A B a L R k X (readMark a)
    have m : Measurable (fun z : Ω × ℝ => (N z.1,z.2)) :=
      (hc.1.comp measurable_fst).prodMk measurable_snd
    refine (mg.comp m).aemeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good hc).2] with z hn
    exact hg _ hn z.2
  have hmeas (a : ℤ) : AEMeasurable (fun ω => ∫⁻ r, f a ω r ∂μ) P :=
    (hm a).lintegral_prod_right'
  calc
    _ = ∑' a, ∫⁻ ω, ∫⁻ r, f a ω r ∂μ ∂P :=
      tsum_congr fun a => (lintegral_lintegral_swap (f := f a) (hm a)).symm
    _ = ∫⁻ ω, ∑' a, ∫⁻ r, f a ω r ∂μ ∂P := (lintegral_tsum hmeas).symm
    _ ≤ _ := by
      rw [moment, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [(depth_and_good hc).2] with ω hn
      exact charge_sum hp hs hn hA hB t L R k X readMark

end TetrominoDeposition.Sh.Contacts
