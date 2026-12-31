/-
Le Chen. The wait count, last part (3): the tests of the redraw. A launch in a short time
beside the cut is one test, and a large difference of the remaining scores beside the cut
fails a test of the range cover. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RedrawTarget
public import TetrominoDeposition.Cell.LocalTests
public import TetrominoDeposition.Cell.StreamSteps
public import TetrominoDeposition.Cell.RangeCoverTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical SpatialTest

namespace Competition

/-- A launch at i, i+1 or i+2 in the physical time (s-Δ,s]. -/
def launchAt (s Δ : Time) (i : ℤ) : Set ClockField :=
  {x | ∃ w : Tag, (w.1 = i ∨ w.1 = i+1 ∨ w.1 = i+2) ∧ x w (s-Δ) < x w s}

lemma launch_local {s Δ L : Time} {R : ℝ} (hL : Δ ≤ L) (hR : 2 ≤ R) (i : ℤ) :
    IsLocal (box s L i R) (launchAt s Δ i) := by
  refine ⟨{y | ∃ w : Tag, (w.1 = i ∨ w.1 = i+1 ∨ w.1 = i+2) ∧ 0 < y (w,s-Δ,s)},?_,?_⟩
  · have e : {y : Observation → ℕ | ∃ w : Tag, (w.1 = i ∨ w.1 = i+1 ∨ w.1 = i+2) ∧
        0 < y (w,s-Δ,s)} = ⋃ w : Tag, {_y | w.1 = i ∨ w.1 = i+1 ∨ w.1 = i+2} ∩
          (fun y : Observation → ℕ => y (w,s-Δ,s)) ⁻¹' Ioi 0 := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_Ioi]
    rw [e]
    exact MeasurableSet.iUnion fun w => (MeasurableSet.const _).inter
      (measurable_pi_apply _ measurableSet_Ioi)
  · ext x
    simp only [launchAt, mem_ofPred_eq, mem_preimage]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    have hd : |((w.1:ℤ):ℝ) - i| ≤ R := by
      rcases hw with e|e|e <;> rw [e] <;> push_cast
      · simpa using by linarith
      · rw [add_sub_cancel_left, abs_one]; linarith
      · rw [add_sub_cancel_left, abs_two]; exact hR
    have hc : s - Δ ≤ s ∧ Ioc (s-Δ) s ⊆ box s L i R w :=
      ⟨tsub_le_self,fun v hv => ⟨hd,(tsub_le_tsub_left hL s).trans_lt hv.1,hv.2⟩⟩
    simp only [region, hc, and_self, ite_true]
    omega

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

lemma launch_one (hc : MarkedClocks α μ N M) (s Δ : Time) (w : Tag) :
    μ {ω | fieldOf (N ω) (M ω) w (s-Δ) < fieldOf (N ω) (M ω) w s} ≤ ENNReal.ofReal Δ := by
  obtain ⟨i,e⟩ := w
  have hz := (stream_law hc i e (tsub_le_self : s-Δ ≤ s)).measureReal_eq
    (p := fun k => k ∈ Ioi 0) (measurableSet_Ioi (a := (0:ℕ)))
  have e₀ : {ω | fieldOf (N ω) (M ω) (i,e) (s-Δ) < fieldOf (N ω) (M ω) (i,e) s} =
      {ω | stream e (N ω) (M ω) i s - stream e (N ω) (M ω) i (s-Δ) ∈ Ioi 0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_Ioi, tsub_pos_iff_lt]
    rfl
  rw [e₀, ← ofReal_measureReal, hz]
  refine ENNReal.ofReal_le_ofReal ?_
  have e₁ : {k : ℕ | k ∈ Ioi 0} = {0}ᶜ := by ext k; simp [Nat.pos_iff_ne_zero]
  rw [e₁, probReal_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_real_singleton]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
  have hi : intensity α e ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    cases e
    · simp [intensity]
    · simp only [intensity, ite_true]
      exact α.2.2
  have hs : s - (s-Δ) ≤ Δ := tsub_le_iff_left.2 le_tsub_add
  have h₁ : ((intensity α e * (s - (s-Δ)) : Time) : ℝ) ≤ Δ :=
    NNReal.coe_le_coe.2 ((mul_le_mul' hi hs).trans_eq (one_mul _))
  have h₂ := Real.add_one_le_exp (-((intensity α e * (s - (s-Δ)) : Time) : ℝ))
  linarith

lemma launch_prob (hc : MarkedClocks α μ N M) (s Δ : Time) (i : ℤ) :
    μ {ω | fieldOf (N ω) (M ω) ∈ launchAt s Δ i} ≤ ENNReal.ofReal (6*Δ) := by
  let T : Finset Tag := ({i,i+1,i+2} : Finset ℤ) ×ˢ Finset.univ
  have hs : {ω | fieldOf (N ω) (M ω) ∈ launchAt s Δ i} ⊆
      ⋃ w ∈ T, {ω | fieldOf (N ω) (M ω) w (s-Δ) < fieldOf (N ω) (M ω) w s} := by
    rintro ω ⟨w,hw,h⟩
    exact mem_iUnion₂.2 ⟨w,by simp [T, hw],h⟩
  refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun w _ => launch_one hc s Δ w).trans ?_))
  have hT : T.card ≤ 6 := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul Finset.card_le_three
      (by decide : (Finset.univ : Finset Bool).card ≤ 2)
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
  gcongr
  have : ENNReal.ofReal 6 = ((6:ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; norm_num
  rw [this]
  exact_mod_cast hT

lemma one_le_cap {K : ℝ} (hK : 1 ≤ K) (j : ℕ) :
    (1 : ℕ∞) ≤ ((⌈K * (1 + (2:ℝ)^j)^K⌉₊ : ℕ) : ℕ∞) := by
  have h : 1 ≤ ⌈K * (1 + (2:ℝ)^j)^K⌉₊ := by
    rw [Nat.one_le_ceil_iff]; positivity
  exact_mod_cast h

/-- The launch beside the cut as a list of tests; only entry 0 is active. -/
lemma launch_list (hc : MarkedClocks α μ N M) {om K c : ℝ} (hK : 2 ≤ K) (m : ℕ) {Δ : Time}
    (h1 : Δ ≤ 1) (hp : 6*(Δ:ℝ) ≤ Real.exp (-(c * (2:ℝ)^((m:ℝ) * (1-om))))) (s : Time) (i : ℤ) :
    Redraw.TestList μ N M s i om (1/4) K c (4*2^m) (fun _ => m) (fun _ => 0) (fun _ => 0)
      (fun k => if k = 0 then univ else ∅) (fun _ => launchAt s Δ i) := by
  have hp1 : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have hR : 2 ≤ K * 2^m := by nlinarith
  refine ⟨fun k => ⟨by linarith, by dsimp only; split <;> simp, ?_, ?_⟩, fun x j => ?_⟩
  · simp only [tsub_zero, add_zero]
    refine launch_local (h1.trans ?_) hR i
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
    push_cast; linarith
  · refine (launch_prob hc s Δ i).trans (ENNReal.ofReal_le_ofReal (hp.trans ?_))
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
  · refine le_trans ?_ (one_le_cap (by linarith : (1:ℝ) ≤ K) j)
    rw [Set.encard_le_one_iff]
    rintro k k' ⟨-,hk⟩ ⟨-,hk'⟩
    dsimp only at hk hk'
    split_ifs at hk hk' <;> simp_all

lemma launch_failed (s Δ : Time) (i : ℤ) {x : ClockField} (h : x ∈ launchAt s Δ i) :
    x ∈ Redraw.failed s (fun k : ℕ => if k = 0 then univ else ∅) (fun _ => launchAt s Δ i) :=
  ⟨0,by simp,h⟩

/-- The tests of the range cover at the radius 2^m as a list. -/
lemma range_list {om K C c : ℝ} (hK : 1 ≤ K) (hCK : C ≤ K) (m : ℕ) (s : Time)
    (i : ℤ) {Ψ : ℕ → Set ClockField}
    (hl : ∀ e, IsLocal (box s ((2:ℝ)^e * ((2^m : ℕ):ℝ)).toNNReal i ((2:ℝ)^e * ((2^m : ℕ):ℝ))) (Ψ e))
    (hp : ∀ e, μ.real {ω | fieldOf (N ω) (M ω) ∈ Ψ e} ≤
      C * Real.exp (-(c * ((2:ℝ)^e * ((2^m : ℕ):ℝ))^(1-om)))) :
    Redraw.TestList μ N M s i om (1/4) K c (4*2^m) (fun e => e+m) (fun _ => 0) (fun _ => 0)
      (fun _ => univ) Ψ := by
  have he : ∀ e : ℕ, (2:ℝ)^e * ((2^m : ℕ):ℝ) = 2^(e+m) := fun e => by push_cast; rw [pow_add]
  refine ⟨fun e => ⟨?_, MeasurableSet.univ, ?_, ?_⟩, fun x j => ?_⟩
  · have : (2:ℝ)^m ≤ 2^(e+m) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only; linarith
  · have hle : (2:ℝ)^(e+m) ≤ K * 2^(e+m) := le_mul_of_one_le_left (by positivity) hK
    simp only [tsub_zero, add_zero]
    have := hl e
    rw [he] at this
    exact this.mono fun p => box_mono (Real.toNNReal_le_toNNReal hle) (by simpa using hle) p
  · rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((hp e).trans ?_)
    rw [he, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right hCK (Real.exp_pos _).le
  · refine le_trans ?_ (one_le_cap hK j)
    rw [Set.encard_le_one_iff]
    rintro k k' ⟨hk,-⟩ ⟨hk',-⟩
    dsimp only at hk hk'
    omega

end Law

end Competition

end TetrominoDeposition.Cell
