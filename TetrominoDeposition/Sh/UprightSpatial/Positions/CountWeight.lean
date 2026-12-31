/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountWeight.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountMove
public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountRead
public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountSum
import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {t r : Time}

open Cell (ClockField fieldOf clocksOf clocks_meas)
open Cell.BoxRedraw (redraw redraw_meas)
open Cell.Competition (countsOf countsOf_field countsOf_meas)
open Cell.FixedCount (budget charge)
open BarTest (band)
variable {W : Counts → ℤ} {h a : ℝ} {d j : ℕ} {i : ℤ}

open scoped Classical

def nearbySite (t r : Time) (a : ℝ) (d : ℕ) (i : ℤ) : Set ClockField :=
  {x | ∃ k ∈ seen t r a (countsOf x), |i-k| ≤ (d:ℤ)}

def witnessWeight (t r : Time) (a : ℝ) (d j : ℕ) (i : ℤ) : ClockField → ℝ≥0∞ :=
  (nearbySite t r a d i).indicator fun x => (((seen t r a (countsOf x)).ncard:ℝ≥0∞) + d)^j

lemma nearby_meas : MeasurableSet (nearbySite t r a d i) := by
  unfold nearbySite
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun k => ?_
  by_cases hk : |i-k| ≤ (d:ℤ)
  · simp only [hk,and_true]
    exact countsOf_meas (seen_mem t r a k)
  · simp [hk]

lemma weight_meas : Measurable (witnessWeight t r a d j i) :=
  ((measurable_of_countable fun k : ℕ => ((k:ℝ≥0∞)+d)^j).comp
    ((seen_size t r a).comp countsOf_meas)).indicator nearby_meas

variable {n : Counts}

lemma weight_eq (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (B : Cell.Bits) :
    witnessWeight t r a d j i (fieldOf n B) =
      {n | ∃ k ∈ sites n t r a, |i-k| ≤ (d:ℤ)}.indicator
        (fun n => ((count n t r a:ℝ≥0∞)+d)^j) n := by
  simp only [witnessWeight,nearbySite,indicator,mem_ofPred_eq,countsOf_field hn.1,
    seen_eq hp hs hn,count]

omit [IsProbabilityMeasure μ] in
lemma weight_integral (hp : PathMaxima) (hs : ScoreMaxima) (hn : ∀ᵐ x ∂μ, good (N x)) :
    (∫⁻ x, witnessWeight t r a d j i (fieldOf (N x) full) ∂μ) = byWitness μ N t r j a d i := by
  refine lintegral_congr_ae ?_
  filter_upwards [hn] with x hx
  rw [weight_eq hp hs hx]
  simp only [indicator,mem_ofPred_eq]

lemma weight_step (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    {m : Counts} (hm : good m) (B : Cell.Bits) (S : Finset ℤ) {K : ℕ}
    (move : ∀ x ∈ sites n t r h, x ∈ sites m t r a ∨
      ∃ z ∈ S, |x-z| < (K:ℤ) ∧ ∃ k ∈ sites m t r a, |k-z| < (K:ℤ))
    (hl : 2*K ≤ d) (hd : S.card * (2*K) ≤ d) :
    witnessWeight t r h 0 j i (fieldOf n full) ≤ witnessWeight t r a d j i (fieldOf m B) := by
  rw [weight_eq hp hs hn,weight_eq hp hs hm]
  by_cases hi : i ∈ sites n t r h
  · have hgate : ∃ k ∈ sites m t r a, |i-k| ≤ (d:ℤ) := by
      rcases move i hi with h|⟨z,_,h₁,k,hk,h₂⟩
      · exact ⟨i,h,by simp⟩
      rw [abs_lt] at h₁ h₂
      exact ⟨k,hk,abs_le.mpr (by omega)⟩
    let J := S.biUnion fun z => Finset.Ioo (z - K) (z + K)
    have hsub : sites n t r h ⊆ sites m t r a ∪ (J : Set ℤ) := by
      intro x hx
      rcases move x hx with h|⟨z,hz,h₁,_⟩
      · exact .inl h
      rw [abs_lt] at h₁
      exact .inr (Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_Ioo.mpr (by omega)⟩)
    have hcard : J.card ≤ d := by
      refine (Finset.card_biUnion_le_card_mul _ _ (2*K) fun z _ => ?_).trans hd
      rw [Int.card_Ioo]
      omega
    have hsize : count n t r h ≤ count m t r a + d := by
      refine (ncard_le_ncard hsub ((sites_finite hp hm t r a).union J.finite_toSet)).trans
        ((ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _))
      simpa using hcard
    simp only [indicator,mem_ofPred_eq,Nat.cast_zero,abs_nonpos_iff,sub_eq_zero,
      exists_eq_right',hi,hgate,ite_true,add_zero]
    apply pow_le_pow_left
    exact_mod_cast hsize
  · simp only [indicator,mem_ofPred_eq,Nat.cast_zero,abs_nonpos_iff,sub_eq_zero,
      exists_eq_right',hi,ite_false]
    exact bot_le

end TetrominoDeposition.Sh.UprightSpatial.Positions
