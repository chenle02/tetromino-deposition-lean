/-
Le Chen. Counts and marks read back from the stored record of a half.
The total of the two colours gives the counts. The mark of the launch k+1 is
the colour that gains a unit between the levels k and k+1, at dense times.
-/
module

public import TetrominoDeposition.Cell.HalfSwapLaw
public import TetrominoDeposition.Cell.ColourJumps
public import TetrominoDeposition.Graphical.Arrivals

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

/-- Total on the whole coordinate space, exact on stored fields. -/
def readCounts (x : RecordZ) : Counts :=
  fun i t => (x (i,true) t).toNat + (x (i,false) t).toNat

def Risen (x : RecordZ) (p : ℤ × ℕ) : Prop :=
  ∃ a b : ℕ, readCounts x p.1 (CountingPath.d a) = p.2 ∧ readCounts x p.1 (CountingPath.d b) = p.2+1 ∧
    (x (p.1,true) (CountingPath.d b)).toNat = (x (p.1,true) (CountingPath.d a)).toNat + 1

open Classical in
def readBits (x : RecordZ) : Bits := fun p => decide (Risen x p)

lemma toNat_meas (p : Tag) (t : Time) : Measurable fun x : RecordZ => (x p t).toNat :=
  (measurable_of_countable Int.toNat).comp ((measurable_pi_apply t).comp (measurable_pi_apply p))

lemma readCounts_meas : Measurable readCounts :=
  Measurable.of_eval fun i => Measurable.of_eval fun t =>
    (toNat_meas (i,true) t).add (toNat_meas (i,false) t)

lemma readBits_meas : Measurable readBits := by
  classical
  refine Measurable.of_eval fun p => ?_
  have hc (t : Time) : Measurable fun x : RecordZ => readCounts x p.1 t :=
    readCounts_meas.eval.eval
  have hs : MeasurableSet {x : RecordZ | Risen x p} := by
    simp only [Risen, setOf_exists]
    refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
    exact (measurableSet_eq_fun (hc _) measurable_const).inter
      ((measurableSet_eq_fun (hc _) measurable_const).inter
        (measurableSet_eq_fun (toNat_meas _ _) ((toNat_meas _ _).add_const 1)))
  refine measurable_to_bool ?_
  convert hs using 1
  ext x
  simp [readBits]

variable {n : Counts} {b : Bits}

lemma readCounts_store (hn : regular n) (b : Bits) :
    readCounts (storeField (fieldOf n b)) = n := by
  funext i t
  simpa only [readCounts, storeField, Int.toNat_natCast, fieldOf] using
    (decomposition n hn b).1 i t

lemma hits_succ (b : ℕ → Bool) (k : ℕ) :
    hits b 0 (k+1) = hits b 0 k + if b k = true then 1 else 0 := by
  simp only [hits, Finset.card_filter, Finset.sum_range_succ, zero_add]

/-- The value at a time is seen again at a time of the dense sequence. -/
lemma value_seen (hn : regular n) (i : ℤ) (u : Time) : ∃ a, n i (CountingPath.d a) = n i u := by
  have hc : Tendsto (n i) (𝓝[>] u) (𝓝 (n i u)) := (hn i).2.2.1.isRightContinuous u
  rw [nhds_discrete, tendsto_pure] at hc
  obtain ⟨w,hw,hwu⟩ := (hc.and self_mem_nhdsWithin).exists
  obtain ⟨a,ha,ha'⟩ := CountingPath.sample_between (show u < w from hwu)
  exact ⟨a,le_antisymm (((hn i).2.1 ha'.le).trans hw.le) ((hn i).2.1 ha.le)⟩

/-- Every level up to a reached one is seen at a time of the dense sequence. -/
lemma level_seen (hn : regular n) {i : ℤ} {k : ℕ} {t : Time} (h : k ≤ n i t) :
    ∃ a, n i (CountingPath.d a) = k := by
  rcases h.eq_or_lt with rfl | h
  · exact value_seen hn i t
  obtain ⟨hr,he⟩ := arrival_spec hn h
  let r := arrival n i t k
  have hnb := nhdsLT_neBot_of_exists_lt ⟨0,hr.1⟩
  have hl := (hn i).2.1.tendsto_leftLim r
  rw [show leftLim (n i) r = k from he, nhds_discrete, tendsto_pure] at hl
  obtain ⟨u,hu⟩ := hl.exists
  obtain ⟨a,ha⟩ := value_seen hn i u
  exact ⟨a,ha.trans hu⟩

lemma readBits_store (hn : regular n) (b : Bits) {i : ℤ} {k : ℕ} {t : Time}
    (h : k < n i t) :
    readBits (storeField (fieldOf n b)) (i,k) = b (i,k) := by
  classical
  have hv (u : Time) : (storeField (fieldOf n b) (i,true) u).toNat =
      hits (fun j => b (i,j)) 0 (n i u) := by
    simp only [storeField, Int.toNat_natCast]; rfl
  have hiff : Risen (storeField (fieldOf n b)) (i,k) ↔ b (i,k) = true := by
    simp only [Risen, readCounts_store hn, hv]
    constructor
    · rintro ⟨a,c,ha,hc,he⟩
      rw [ha,hc,hits_succ] at he
      by_contra hb
      simp [hb] at he
    · intro hb
      obtain ⟨a,ha⟩ := level_seen hn h.le
      obtain ⟨c,hc⟩ := level_seen hn h
      exact ⟨a,c,ha,hc,by rw [ha,hc,hits_succ,if_pos hb]⟩
  rw [Bool.eq_iff_iff, readBits, decide_eq_true_iff, hiff]

/-- Reading back loses nothing of a regular stored record. -/
lemma store_read (hn : regular n) (b : Bits) :
    storeField (fieldOf (readCounts (storeField (fieldOf n b)))
      (readBits (storeField (fieldOf n b)))) = storeField (fieldOf n b) := by
  rw [readCounts_store hn]
  funext p t
  have hh : hits (fun j => readBits (storeField (fieldOf n b)) (p.1,j)) 0 (n p.1 t) =
      hits (fun j => b (p.1,j)) 0 (n p.1 t) := by
    unfold hits
    congr 1
    refine Finset.filter_congr fun k hk => ?_
    simp only [zero_add, readBits_store hn b (Finset.mem_range.mp hk)]
  simp only [storeField, fieldOf, stream, splitAt, splitCount, hh]

/-- If every site has infinitely many launches, the marks are recovered. -/
lemma readBits_eq (hn : regular n) (hu : ∀ i k, ∃ t, k < n i t) (b : Bits) :
    readBits (storeField (fieldOf n b)) = b := by
  funext ⟨i,k⟩
  obtain ⟨t,ht⟩ := hu i k
  exact readBits_store hn b ht

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma sites_unbounded (h : RateOne P N) : ∀ᵐ ω ∂P, ∀ i k, ∃ t, k < N ω i t := by
  have hall : ∀ᵐ ω ∂P, ∀ i : ℤ, ∀ s : ℕ, ∃ t : ℕ, N ω i s < N ω i t := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun s => ?_
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    apply ge_of_tendsto (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine Eventually.of_forall fun m => ?_
    have hs : (s : Time) ≤ ((s + m : ℕ) : Time) := by exact_mod_cast Nat.le_add_right s m
    have hz := (h.2.2.2.2 i _ _ hs).measureReal_eq (p := fun k => k = 0)
      (measurableSet_singleton (0 : ℕ))
    change P.real {ω | N ω i (s + m : ℕ) - N ω i s = 0} =
      (ProbabilityTheory.poissonMeasure (((s + m : ℕ) : Time) - s)).real {0} at hz
    simp only [Nat.cast_add, add_tsub_cancel_left,
      ProbabilityTheory.poissonMeasure_real_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one, NNReal.coe_natCast] at hz
    refine le_trans (measureReal_mono ?_) hz.le
    intro ω hω
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun e => hω ⟨s+m,by simpa only [Nat.cast_add] using e⟩)
  filter_upwards [hall] with ω hw i k
  suffices hk : ∃ t : ℕ, k < N ω i t from hk.imp' _ fun _ => id
  induction k with
  | zero =>
    obtain ⟨t,ht⟩ := hw i 0
    exact ⟨t,(Nat.zero_le _).trans_lt ht⟩
  | succ k ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := hw i s
    exact ⟨t,(Nat.succ_le_of_lt hs).trans_lt ht⟩

end TetrominoDeposition.Cell
