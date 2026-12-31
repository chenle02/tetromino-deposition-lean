/-
Le Chen. Recover the launches and their colours from a stored record. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.HistoryJoinTarget
public import TetrominoDeposition.Cell.FilmModel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.HistoryJoin

open Cell (RecordZ)
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {b : Cell.Bits} {i : ℤ} {k : ℕ}

def count (x : RecordZ) : Counts := fun i t => (x (i,true) t).toNat + (x (i,false) t).toNat

open scoped Classical in
/-- Colour k at site i is E when the E stream grows while the total
passes from k to k+1. A countable set of times is enough. -/
def flag (x : RecordZ) : Cell.Bits := fun p =>
  decide (∃ q r : ℕ, count x p.1 (CountingPath.d q) = p.2 ∧ count x p.1 (CountingPath.d r) = p.2+1 ∧
    x (p.1,true) (CountingPath.d q) < x (p.1,true) (CountingPath.d r))

lemma read_at (p : Cell.Tag) (t : Time) : Measurable (fun x : RecordZ => x p t) :=
  (measurable_pi_apply t).comp (measurable_pi_apply p)

lemma count_meas : Measurable count :=
  Measurable.of_eval fun i => Measurable.of_eval fun t =>
    ((measurable_of_countable Int.toNat).comp (read_at (i,true) t)).add
      ((measurable_of_countable Int.toNat).comp (read_at (i,false) t))

lemma count_at (i : ℤ) (t : Time) : Measurable (fun x : RecordZ => count x i t) :=
  (measurable_pi_apply t).comp ((measurable_pi_apply i).comp count_meas)

lemma flag_meas : Measurable flag := by
  classical
  refine Measurable.of_eval fun p => measurable_to_bool ?_
  have h : MeasurableSet {x : RecordZ | ∃ q r : ℕ, count x p.1 (CountingPath.d q) = p.2 ∧
      count x p.1 (CountingPath.d r) = p.2+1 ∧
      x (p.1,true) (CountingPath.d q) < x (p.1,true) (CountingPath.d r)} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun r =>
      (measurableSet_eq_fun (count_at _ _) measurable_const).inter
        ((measurableSet_eq_fun (count_at _ _) measurable_const).inter
          (measurableSet_lt (read_at _ _) (read_at _ _)))
  convert h using 1
  ext x
  simp only [flag,mem_preimage,mem_singleton_iff,decide_eq_true_eq,mem_ofPred_eq]

lemma count_store (hn : regular n) (b : Cell.Bits) :
    count (Cell.storeField (Cell.fieldOf n b)) = n := by
  funext i t
  simp only [count,Cell.storeField,Cell.fieldOf,Int.toNat_natCast]
  exact (Cell.decomposition n hn b).1 i t

/-- A regular path stays constant for a while after each time. -/
lemma dense_value (hn : regular n) (i : ℤ) (t : Time) : ∃ q, n i (CountingPath.d q) = n i t := by
  have hc : ContinuousWithinAt (n i) (Ioi t) t := (hn i).2.2.1.isRightContinuous t
  have he : ∀ᶠ u in 𝓝[>] t, n i u = n i t :=
    hc.eventually_mem ((isOpen_discrete ({n i t} : Set ℕ)).mem_nhds rfl)
  obtain ⟨u,hu,hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp he
  obtain ⟨q,h₁,h₂⟩ := CountingPath.sample_between hu
  exact ⟨q,hs ⟨h₁,h₂⟩⟩

lemma dense_count (hn : regular n) (hu : ∀ k : ℕ, ∃ t : Time, k < n i t) (k : ℕ) :
    ∃ q, n i (CountingPath.d q) = k := by
  cases k with
  | zero =>
    obtain ⟨q,hq⟩ := dense_value hn i 0
    exact ⟨q,hq.trans (hn i).1⟩
  | succ k =>
    obtain ⟨t,ht⟩ := hu k
    obtain ⟨hr,hl⟩ := arrival_spec hn ht
    obtain ⟨q,hq⟩ := dense_value hn i (arrival n i t k)
    refine ⟨q,hq.trans ?_⟩
    rw [((hn i).2.2.2.2 _ hr).1,hl]

lemma flag_store (hn : regular n) (hu : ∀ i : ℤ, ∀ k : ℕ, ∃ t : Time, k < n i t)
    (b : Cell.Bits) : flag (Cell.storeField (Cell.fieldOf n b)) = b := by
  classical
  funext ⟨i,k⟩
  have hv : ∀ t, Cell.storeField (Cell.fieldOf n b) (i,true) t =
      (Cell.tally true (fun j => b (i,j)) (n i t) : ℤ) := fun t => rfl
  have key : (∃ q r : ℕ, n i (CountingPath.d q) = k ∧ n i (CountingPath.d r) = k+1 ∧
      (Cell.tally true (fun j => b (i,j)) (n i (CountingPath.d q)) : ℤ) <
        Cell.tally true (fun j => b (i,j)) (n i (CountingPath.d r))) ↔ b (i,k) = true := by
    constructor
    · rintro ⟨q,r,hq,hr,hlt⟩
      rw [hq,hr,Cell.tally_step] at hlt
      by_contra h
      simp [h] at hlt
    · intro h
      obtain ⟨q,hq⟩ := dense_count hn (hu i) k
      obtain ⟨r,hr⟩ := dense_count hn (hu i) (k+1)
      refine ⟨q,r,hq,hr,?_⟩
      rw [hq,hr,Cell.tally_step]
      simp [h]
  simp only [flag,count_store hn b,hv,key]
  simp

lemma unbounded (h : Clocks P N) : ∀ᵐ ω ∂P, ∀ i : ℤ, ∀ k : ℕ, ∃ t : Time, k < N ω i t := by
  refine ae_all_iff.mpr fun i => ?_
  have hall : ∀ᵐ ω ∂P, ∀ s : ℕ, ∃ t : ℕ, N ω i s < N ω i t := by
    refine ae_all_iff.mpr fun s => ?_
    rw [ae_iff,← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    apply ge_of_tendsto (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine Eventually.of_forall fun m => ?_
    have hs : (s : Time) ≤ ((s + m : ℕ) : Time) := by exact_mod_cast Nat.le_add_right s m
    have hz := (h.2.2.2.2 i s _ hs).measureReal_eq (p := fun k => k = 0)
      (measurableSet_singleton (0 : ℕ))
    change P.real {ω | N ω i (s + m : ℕ) - N ω i s = 0} =
      (poissonMeasure (((s + m : ℕ) : Time) - s)).real {0} at hz
    simp only [Nat.cast_add,add_tsub_cancel_left,poissonMeasure_real_singleton,pow_zero,
      Nat.factorial_zero,Nat.cast_one,mul_one,div_one,NNReal.coe_natCast] at hz
    refine le_trans (measureReal_mono ?_) hz.le
    intro ω hω
    exact Nat.sub_eq_zero_of_le
      (le_of_not_gt fun e => hω ⟨s+m,by simpa only [Nat.cast_add] using e⟩)
  filter_upwards [hall] with ω hw k
  have hk : ∃ s : ℕ, k < N ω i s := by
    induction k with
    | zero =>
      obtain ⟨t,ht⟩ := hw 0
      exact ⟨t,lt_of_le_of_lt (Nat.zero_le _) ht⟩
    | succ k ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨t,ht⟩ := hw s
      exact ⟨t,lt_of_le_of_lt (Nat.succ_le_of_lt hs) ht⟩
  obtain ⟨s,hs⟩ := hk
  exact ⟨s,hs⟩

/-- Marked clocks depend on the law of the counts and colours, once the
paths of the new counts are known to be regular. -/
lemma marked_law {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {α : unitInterval} {M : Ω → Cell.Bits} {N' : S → Counts} {M' : S → Cell.Bits}
    (hc : MarkedClocks α P N M) (h₁ : Measurable N') (h₂ : Measurable M')
    (hp : ∀ᵐ w ∂Q, ∀ a, N' w a 0 = 0 ∧ Monotone (N' w a) ∧ IsCadlag (N' w a))
    (he : IdentDistrib (fun ω => (N ω,M ω)) (fun w => (N' w,M' w)) P Q) :
    MarkedClocks α Q N' M' := by
  have hN : IdentDistrib N N' P Q := he.comp measurable_fst
  have hM : IdentDistrib M M' P Q := he.comp measurable_snd
  obtain ⟨⟨mn,_,hi,hj,hl⟩,mb,hb,hu,hv⟩ := hc
  refine ⟨⟨h₁,hp,Cell.Chord.carry_independence mn h₁ hN (fun i f => f i)
    (fun _ => measurable_pi_apply _) hi,?_,?_⟩,h₂,?_,
    Cell.Chord.carry_independence mb h₂ hM (fun i f => f i)
      (fun _ => measurable_pi_apply _) hu,
    fun i => (hM.comp (measurable_pi_apply i)).hasLaw (hv i)⟩
  · intro i n t ht
    exact Cell.Chord.carry_independence mn h₁ hN
      (fun j : Fin n => fun f => f i (t j.succ) - f i (t j.castSucc))
      (fun _ => by fun_prop) (hj i n t ht)
  · intro i s t hst
    have h : Measurable (fun f : Counts => f i t - f i s) := by fun_prop
    exact (hN.comp h).hasLaw (hl i s t hst)
  apply (indepFun_iff_map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable).mpr
  rw [← he.map_eq,← hN.map_eq,← hM.map_eq]
  exact hb.map_prod_eq_prod_map_map mn.aemeasurable mb.aemeasurable

end TetrominoDeposition.Shells.HistoryJoin
