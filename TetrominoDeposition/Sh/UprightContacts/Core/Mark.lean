/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ Mark, MarkCost,
ReaderMark, Charge, EndMark.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.IntegerDefs
public import TetrominoDeposition.Sh.UprightContacts.Core.Maxima
public import TetrominoDeposition.Cell.ContactLastAge
public import TetrominoDeposition.Sh.UprightContacts.Core.Reader
public import TetrominoDeposition.Sh.UprightContacts.Core.Expect

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
namespace TetrominoDeposition.Sh.Upright.IntegerContacts

variable {M M' b ℓ : ℝ}

/-- Whole allowance for the new maximum M' at the original observation. -/
def markAllowance (M M' b ℓ : ℝ) : ℤ := ⌈M' - M - 0.999 * b * ℓ⌉

/-- The rounding loss is strictly below one. At bℓ = 1000 this still leaves
the threshold above M + 0.998bℓ used by the double exclusion. -/
lemma markAllowance_bounds (hsize : 1000 ≤ b * ℓ)
    (hlo : M + 0.999 * b * ℓ ≤ M') (hhi : M' ≤ M + 3.001 * b * ℓ) :
    let i := markAllowance M M' b ℓ
    0 ≤ i ∧ i ≤ ⌈2.002 * b * ℓ⌉ ∧ (i : ℝ) ≤ 4 * b * ℓ ∧
      M + 0.998 * b * ℓ < M' - i ∧ M' - i ≤ M + 0.999 * b * ℓ := by
  dsimp only [markAllowance]
  have hround := Int.ceil_lt_add_one (M' - M - 0.999 * b * ℓ)
  refine ⟨Int.ceil_nonneg (by linarith only [hlo]), Int.ceil_mono (by linarith only [hhi]),
    ?_, ?_, ?_⟩
  · linarith only [hround, hhi, hsize]
  · linarith only [hround, hsize]
  · linarith only [Int.le_ceil (M' - M - 0.999 * b * ℓ)]

/-- Q d consists of physical cuts at which both best labels can reach score d.
Ages after the slab correspond to cuts strictly below e. For the chosen i,
the cut s qualifies and every qualifying age is at most R beyond its age.
This is the pointwise criterion for retaining s, even if the supremum of
the qualifying ages is not attained. -/
theorem retained_after_slab {Q : ℝ → Set ℝ} (hQ : Antitone Q) {s e R : ℝ}
    (hsize : 1000 ≤ b * ℓ)
    (hlo : M + 0.999 * b * ℓ ≤ M') (hhi : M' ≤ M + 3.001 * b * ℓ)
    (hs : s ∈ Q (M + 0.999 * b * ℓ))
    (hno : ∀ u < e, u ∉ Q (M + 0.998 * b * ℓ)) (he : s - R ≤ e) :
    ∃ i : ℤ, 0 ≤ i ∧ (i : ℝ) ≤ 4 * b * ℓ ∧ s ∈ Q (M' - i) ∧
      ∀ u ∈ Q (M' - i), s - R ≤ u := by
  obtain ⟨hi, -, hi', hlow, hupp⟩ := markAllowance_bounds hsize hlo hhi
  refine ⟨markAllowance M M' b ℓ, hi, hi', hQ hupp hs, fun u hu => he.trans ?_⟩
  exact le_of_not_gt fun h => hno u h (hQ hlow.le hu)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

open Cell.LastAge

variable {n : Counts} {t : Time} {A B : Sources} {a : ℤ} {M b ℓ s e R : ℝ}

/-- The times with two qualifying labels, whether adjacent or not. -/
def qualify (n : Counts) (t : Time) (A B : Sources) (a : ℤ) (d : ℝ) : Set ℝ :=
  {u ∈ Ioc (0 : ℝ) (t : ℝ) | Both n t u.toNNReal A B a d}

lemma qualify_anti (n : Counts) (t : Time) (A B : Sources) (a : ℤ) :
    Antitone (qualify n t A B a) :=
  fun _ _ h _ hu => ⟨hu.1, hu.2.mono h⟩

/-- Retain physical times within R of the early end of the qualifying set.
The measure-based version of the end test also admits isolated times. -/
def markedCuts (n : Counts) (t : Time) (A B : Sources) (a i : ℤ) (R : ℝ) : Set ℝ :=
  marked (qualify n t A B a (jointBest n t A B a - i)) R

/-- On the new record the original observation receives a mark at its
original price. The highest level tested here includes the rounding loss. -/
lemma slab_marked (hsize : 1000 ≤ b * ℓ)
    (hlo : M + 0.999 * b * ℓ ≤ jointBest n t A B a)
    (hhi : jointBest n t A B a ≤ M + 3.001 * b * ℓ)
    (hs : s ∈ Ioc (0 : ℝ) (t : ℝ))
    (hsuc : Both n t s.toNNReal A B a (M + 0.999 * b * ℓ))
    (hno : ∀ u ∈ Ioc (0 : ℝ) (t : ℝ), u < e →
      ¬ Both n t u.toNNReal A B a (M + 0.998 * b * ℓ)) (he : s - R ≤ e) :
    ∃ i : ℤ, 0 ≤ i ∧ (i : ℝ) ≤ 4 * b * ℓ ∧ s ∈ markedCuts n t A B a i R := by
  obtain ⟨i, hi, hi', hq, hrest⟩ := retained_after_slab (qualify_anti n t A B a)
    hsize hlo hhi ⟨hs, hsuc⟩ (fun u hu hm => hno u hm.1 hu hm.2) he
  exact ⟨i, hi, hi', mem_marked hq hrest⟩

/-- For each allowance i the total time over all marked prices is at
most (2i+1)R. This includes an empty qualifying set and i = 0. -/
lemma markedCuts_sum (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hA : A ≠ []) (hB : B ≠ []) (t : Time) {i : ℤ} (hi : 0 ≤ i) (R : ℝ) :
    ∑' a, volume (markedCuts n t A B a i R) ≤
      ENNReal.ofReal (2 * (i : ℝ) + 1) * ENNReal.ofReal R := by
  refine price_sum_le (classBest n t A - classBest n t B)
    (by exact_mod_cast hi) _ _ ?_ (fun _ => marked_volume)
  intro a ha
  obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero ha
  exact hu.1.2.price hp hs hn (Real.toNNReal_le_iff_le_coe.mpr hu.1.1.2) hA hB

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

namespace Reader

private lemma opposite_lists {n : Counts} {t s : Time} {A B : Sources} {a x y : ℤ}
    (h : opposite (priced n t s A B a x) (priced n t s A B a y)) :
    A ≠ [] ∧ B ≠ [] := by
  constructor
  · rintro rfl
    simp [opposite,priced,arrivalScore] at h
  · rintro rfl
    simp [opposite,priced,arrivalScore] at h

/-- For two opposite labels, the two qualifying tests are equivalent
to pointwise comparisons with every site at the same cut. -/
private lemma relative_iff (hp : PathMaxima) (hs : ScoreMaxima) {n : Counts} (hn : good n)
    {s t : Time} (hst : s ≤ t) (A B : Sources) (a : ℤ) (d : ℝ) :
    let p := priced n t s A B a
    let V := total n t s A B a
    (∃ x y : ℤ, opposite (p x) (p y) ∧
      ∀ k : ℤ, V k ≤ V x + (d : WithBot ℝ) ∧ V k ≤ V y + (d : WithBot ℝ)) ↔
      Both n t s A B a (jointBest n t A B a - d) := by
  intro p V
  have bound (z : ℤ) :
      ((jointBest n t A B a - d : ℝ) : WithBot ℝ) ≤ V z ↔
        (jointBest n t A B a : WithBot ℝ) ≤ V z + (d : WithBot ℝ) := by
    rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := d)),
      ← WithBot.coe_add, sub_add_cancel]
  constructor
  · rintro ⟨x,y,hcol,h⟩
    obtain ⟨ha,hb⟩ := opposite_lists hcol
    obtain ⟨k,hk⟩ := (jointBest_cut hp hs hn hst ha hb a).1
    have eq : V k = (jointBest n t A B a : WithBot ℝ) := hk
    exact ⟨x,y,hcol,(bound x).mpr (eq.ge.trans (h k).1),
      (bound y).mpr (eq.ge.trans (h k).2)⟩
  · rintro ⟨x,y,hcol,hx,hy⟩
    obtain ⟨ha,hb⟩ := opposite_lists hcol
    refine ⟨x,y,hcol,fun k => ?_⟩
    have hu := (jointBest_cut hp hs hn hst ha hb a).2 (mem_range_self k)
    exact ⟨hu.trans ((bound x).mp hx),hu.trans ((bound y).mp hy)⟩

/-- Both labels qualify. Here the two sites need not be adjacent. -/
def pairEvent (t : Time) (A B : Sources) (a : ℤ) (d : ℝ) : Set Record :=
  {z | z.2 ∈ Ioc (0 : ℝ) (t : ℝ) ∧
    ∃ x y : ℤ, opposite (labels t A B a x z) (labels t A B a y z) ∧
      ∀ k : ℤ, value t A B a k z ≤ value t A B a x z + (d : WithBot ℝ) ∧
        value t A B a k z ≤ value t A B a y z + (d : WithBot ℝ)}

lemma pairEvent_meas (t : Time) (A B : Sources) (a : ℤ) (d : ℝ) :
    MeasurableSet (pairEvent t A B a d) := by
  have cut : MeasurableSet {z : Record | z.2 ∈ Ioc (0 : ℝ) (t : ℝ)} :=
    measurable_snd measurableSet_Ioc
  have pair (i j : ℤ) : MeasurableSet {z | opposite (labels t A B a i z)
      (labels t A B a j z)} :=
    (labels_read t A B a i) (fun z p => opposite p (labels t A B a j z)) fun p =>
      (labels_read t A B a j) (fun _ q => opposite p q) fun q => test_const (opposite p q)
  have near (k i : ℤ) : MeasurableSet {z | value t A B a k z ≤
      value t A B a i z + (d : WithBot ℝ)} :=
    (value_read t A B a k) (fun z u => u ≤ value t A B a i z + (d : WithBot ℝ)) fun u =>
      (value_read t A B a i) (fun _ v => u ≤ v + (d : WithBot ℝ)) fun v => test_const (u ≤ v + (d : WithBot ℝ))
  exact cut.inter (test_exists fun i => test_exists fun j => (pair i j).inter
    (test_forall fun k => (near k i).inter (near k j)))

lemma pairEvent_eq (hp : PathMaxima) (hs : ScoreMaxima) {n : Counts} (hn : good n)
    (t : Time) (A B : Sources) (a : ℤ) (d : ℝ) :
    {r | (n,r) ∈ pairEvent t A B a d} = qualify n t A B a (jointBest n t A B a - d) := by
  ext r
  by_cases hr : r ∈ Ioc 0 (t : ℝ)
  · have hrt := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have he (D : Sources) (x : ℤ) : arrive t D x (n,r) = arrivalScore n t r.toNNReal D x := by
      simp only [arrive,arrivalScore,read_best_eq hp hn hrt (le_refl t)]
    have hl (x : ℤ) : labels t A B a x (n,r) = priced n t r.toNNReal A B a x := by
      simp only [labels,priced,he]
    have hv (x : ℤ) : value t A B a x (n,r) = total n t r.toNNReal A B a x := by
      simp only [value,hl,read_free_eq hp hs hn hrt,total,continuation]
    simp only [pairEvent,qualify,mem_ofPred_eq,hr,true_and,hl,hv]
    exact relative_iff hp hs hn hrt A B a d
  · simp only [pairEvent,qualify,mem_ofPred_eq,hr,false_and]

end Reader

open Reader Cell.LastAge

/-- The inner volume condition uses the entire qualifying section of
the same record. The equality holds at every real observation time. -/
lemma markedCuts_reader (hp : PathMaxima) (hs : ScoreMaxima) (t : Time)
    (A B : Sources) (a i : ℤ) (R : ℝ) :
    ∃ E : Set (Counts × ℝ), MeasurableSet E ∧ ∀ n : Counts, good n →
      ∀ r : ℝ, (n,r) ∈ E ↔ r ∈ markedCuts n t A B a i R := by
  refine ⟨_,marked_meas (pairEvent_meas t A B a i) R,?_⟩
  intro n hn r
  change r ∈ marked {u | (n,u) ∈ pairEvent t A B a i} R ↔ _
  rw [markedCuts,pairEvent_eq hp hs hn]

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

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

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

variable {n : Counts} {s t : Time} {A B : Sources} {a : ℤ} {L : ℕ} {h X R : ℝ}

/-- At a cut with at most R time left, the two original labels already
qualify at integer allowance L. Every other qualifying cut is positive. -/
lemma Contact.end_mark (e : Contact n t s A B a h) (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hA : A ≠ []) (hB : B ≠ []) (hs0 : 0 < s) (hst : s ≤ t)
    (hsR : (s : ℝ) ≤ R) (hL : h ≤ L) :
    (s : ℝ) ∈ chargedCuts n t A B a L R := by
  refine ⟨L, Int.natCast_nonneg L, le_rfl, ?_⟩
  unfold markedCuts
  refine Cell.LastAge.mem_marked ?_ (fun _ hu => (sub_nonpos.mpr hsR).trans hu.1.1.le)
  refine ⟨⟨NNReal.coe_pos.mpr hs0, NNReal.coe_le_coe.mpr hst⟩, ?_⟩
  rw [Real.toNNReal_coe, Int.cast_natCast]
  exact ((e.mono hL).both hp hs hn hst hA hB)

/-- The identity replacement costs one extra charge, also when k = 0. -/
lemma weight_end_le_charge (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    (hA : A ≠ []) (hB : B ≠ []) (hs0 : 0 < s) (hst : s ≤ t)
    (hsR : (s : ℝ) ≤ R) (hL : h ≤ L) (hX : h ≤ X) (a : ℤ) (k : ℕ) :
    weight n t A B a h k s ≤ charge n t A B a L R k X s := by
  unfold weight charge
  by_cases e : Contact n t s A B a h
  · rw [indicator_of_mem e, indicator_of_mem (e.end_mark hp hs hn hA hB hs0 hst hsR hL)]
    exact pow_le_pow_left₀ bot_le
      ((earlier_le n t s A B h).trans (contactTime_mono n t A B hX)) k
  · rw [indicator_of_notMem e]
    exact bot_le

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
