/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/Find.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.Groups
public import TetrominoDeposition.Sh.UprightInverse.Search.Flat

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical Cell Cell.PhysicalScaleRatio
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {t T : Time} {S : Set Counts} {k L : ℕ}

/-- A prefix maximum is the supremum over the incoming endpoints,
and one finite incoming value attains it. -/
lemma pretest {n : Counts} (hn : good n) (s : Time) (f : ℤ → ℝ) :
    n ∈ endpointEvent s univ (fun _ y => f y) ↔
      ∀ y : ℤ, run (3/4) n full 0 0 s y ≤ f y := by
  rw [endpointEvent_iff hn]
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := run_attained hn s y
    exact h y (mem_univ _) x _ hx
  · exact fun h y _ _ _ hq => (best_le_run hn hq).trans (h y)

lemma union_small {B D : Set Ω} (hN : Clocks P N) (hb : P.real B ≤ 1/5) (hd : P.real D ≤ 1/5) :
    ∃ ω, good (N ω) ∧ ω ∉ B ∧ ω ∉ D := by
  by_contra! h
  have hu : P.real (B ∪ D) = 1 := by
    rw [← probReal_univ (μ := P)]
    apply measureReal_congr
    filter_upwards [search_event hN] with ω hg
    exact iff_of_true (or_iff_not_imp_left.mpr (h ω hg.1)) (mem_univ _)
  linarith [measureReal_union_le (μ := P) B D]

lemma find_batch (hN : Clocks P N) (ht : LocalTest t S)
    (hT : gridTime 0 t (L*k) ≤ T)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ P.real (N ⁻¹' S))
    (hL : (1-q^k)^L ≤ 1/10)
    (f : Time → ℤ → ℝ)
    (hf : ∀ s ≤ T, P.real {ω | ¬ ∀ y, run (3/4) (N ω) full 0 0 s y ≤ f s y} ≤ 1/10)
    {E : Ω → Prop} (he : P.real {ω | ¬ E ω} ≤ 1/5) :
    ∃ (ω : Ω) (a : Time), good (N ω) ∧ E ω ∧ gridTime a t k ≤ T ∧
      (∀ y, run (3/4) (N ω) full 0 0 a y ≤ f a y) ∧
      ∀ j < k, elapsed (gridTime a t j) (N ω) ∈ S := by
  let a := fun i => gridTime 0 t (i*k)
  have ha : Monotone a :=
    fun _ _ h => gridTime_le t.coe_nonneg (Nat.mul_le_mul_right k h)
  have step (i : ℕ) : a (i+1) = gridTime (a i) t k := by
    unfold a
    rw [Nat.succ_mul, gridTime_add]
    simpa only [gridTime_zero, zero_add] using (gridTime_add (gridTime 0 t (i*k)) t 0 k).symm
  let H := fun i => N ⁻¹' endpointEvent (a i) univ (fun _ y => f (a i) y)
  let G := fun i => batch N S t (a i) k
  have hp i : RecProx P (preStopped N (fun _ => full) (a i)) (H i) := by
    have hs := endpoint_local (a i) univ (fun _ y => f (a i) y)
    refine ⟨Prod.fst ⁻¹' _,hs.1.preimage measurable_fst,?_⟩
    filter_upwards [search_event hN] with ω hω
    have hz {n : Counts} (h : good n) : elapsed 0 n = n := by
      funext j r
      simp only [elapsed,zero_add,(h.1 j).1,Nat.sub_zero]
    have h := hs.2 _ hω.1 0 (a i) (by simp)
    rw [hz hω.1,hz (PhysicalModulus.good_stopped hω.1 _ _)] at h
    exact h.symm
  have hmiss : P.real (missed H G L) ≤ 1/5 := by
    refine (missed_mass (Sh.Anchor.full_marked hN) ha (H := H) (G := G)
      (fun _ => hN.1 (endpointEvent_meas ..))
      (fun i => measurableSet_biInter_nat (fun _ => trial_meas hN ht.1 _)) hp
      (fun i => by rw [step]; exact batch_stop hN ht _ _)
      (fun _ => batch_resume hN ht.1 _ _) (pow_pos hq k) (fun i => ?_) L ?_).trans
        (by linarith)
    · unfold G
      rw [batch_prob hN ht]
      exact pow_le_pow_left₀ hq.le hq' _
    · intro i hi
      refine le_trans (le_of_eq ?_) (hf (a i) ((ha hi.le).trans hT))
      apply measureReal_congr
      filter_upwards [search_event hN] with ω hg
      exact not_congr (pretest hg.1 (a i) (f (a i)))
  obtain ⟨ω,hω,hE,hD⟩ := union_small hN he hmiss
  simp only [missed,mem_iInter,mem_compl_iff,not_forall,not_not] at hD
  obtain ⟨i,hi,hH,hG⟩ := hD
  refine ⟨ω,a i,hω,not_not.mp hE,?_,(pretest hω _ _).mp hH,?_⟩
  · rw [← step]
    exact (ha (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans hT
  · exact fun j hj => mem_iInter₂.mp hG j (Finset.mem_range.mpr hj)

end TetrominoDeposition.Sh.Upright.Inverse.Search
