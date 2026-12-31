/-
Le Chen. T:sh-order. Comparing ordinary and accelerated misses. Book, Chapters 13 and
20. Adapted from Cell.WinningMiss, WinningCost, WinningUpper and MeetingEstimate. Stopping
costs at most m per realization.
-/
module

public import TetrominoDeposition.Sh.AnchorMeeting.Probability

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Meeting.Box

open Graphical Cell Cell.Retention

open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b : ℝ} {i : ℤ} {m : ℕ} {Λ : Finset ℤ} {O D A : ParentHistory}
  {E : ℤ → Set ParentHistory}

variable {p : ParentHistory} {x : TrialField} {η : ℝ}

/-- The two scores differ by more than the width b, so at least
one misses the same closed interval. -/
lemma pay_winner {X : Bits}
    (ho : good O.1.1) (hd : good D.1.1) (ha : good A.1.1)
    (hw : ((O,D),X) ∈ winningEdge u r T b m Λ i)
    (hm : anchorAncestor u r T O.1.1 i = 0 → anchorAncestor u r T A.1.1 i = 0)
    (hg : anchorAncestor u r T O.1.1 i = 0 →
      ∀ l, anchorVisits u O.1.1 (Ioc r T) i l → (∀ z ∈ l, z.1 ∈ Λ) →
        lineValue u O T i + anchorRepeats O.1.1 D.1.1 X r T l ≤ lineValue u A T i) (a : ℝ) :
    (readAncestor u r T O i = 0 ∧ O ∈ offBand u T a b i) ∨
    (readAncestor u r T A i = 0 ∧ A ∈ offBand u T a b i) := by
  have hf : O ∈ fitting u r T m Λ i := hw.1
  have hi : anchorAncestor u r T O.1.1 i = 0 := by
    rw [← readAncestor_eq (p:=O) ho]
    exact hf.1
  have hx : b < (repeatValue u r T i ((O,D),X) : ℝ) := hw.2.2
  rw [repeatValue_eq hd] at hx
  have h := hg hi _ (visit_word ho u r T i) hf.2.2
  have he : lineValue u O T i - u*i + b < lineValue u A T i - u*i := by linarith
  rw [readAncestor_eq (p:=O) ho,readAncestor_eq (p:=A) ha]
  exact (disjoint_band (a:=a) he).imp (fun h => ⟨hi,h⟩) (fun h => ⟨hm hi,h⟩)

lemma win_without_stop (hp : good p.1.1) (hrt : r ≤ T) (m : ℕ) (a b : ℝ)
    (hs : boxStop δ u r T p (readBox Λ r T p.1.1) x = 0) :
    let O := maskedHistory p (keepMask x) true
    let A := accelerated δ u r T p (readBox Λ r T p.1.1) x
    let F := markedCost u r T Λ (offBand u T a b)
    winningTotal u r T b m Λ (proposalData p x) ≤ F O + F A := by
  intro O A F
  have ho : good O.1.1 := masked_good (p:=p) hp _ _
  have hd := masked_good (p:=p) hp (keepMask x) false
  have ha : good A.1.1 := masked_good (p:=p) hp _ _
  refine (min_le_right _ _).trans ?_
  unfold F markedCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => eventUnit_split fun hw => ?_
  have hj : Schedule Λ r T p.1.1 (readBox Λ r T p.1.1) :=
    (readBox_spec hp Λ r T _).mpr rfl
  have hc := accept_repeats hj hp hs
  have he := hc.toExtension.compare (t:=T) ⟨hrt,le_rfl⟩ i
  exact pay_winner (O:=O) (A:=A) (D:=maskedHistory p (keepMask x) false)
    (X:=compress (keepMask x) false (extraMask x)) ho hd ha hw
    (fun hi => he.2 (Or.inl hi)) (fun hi _ => hc.gain ⟨hrt,le_rfl⟩ hi) a

lemma win_cost (hp : good p.1.1) (hrt : r ≤ T)
    (δ : unitInterval) (u a b : ℝ) (m : ℕ) (Λ : Finset ℤ) (x : TrialField) :
    let J := readBox Λ r T p.1.1
    let O := maskedHistory p (keepMask x) true
    let A := accelerated δ u r T p J x
    let F := markedCost u r T Λ (offBand u T a b)
    winningTotal u r T b m Λ (proposalData p x) ≤
      (m:ℝ) * boxStop δ u r T p J x + F O + F A := by
  intro J O A F
  by_cases hs : boxStop δ u r T p J x = 0
  · rw [hs,mul_zero,zero_add]
    exact win_without_stop hp hrt m a b hs
  have he : boxStop δ u r T p J x = 1 := by
    unfold boxStop at hs ⊢
    split <;> simp_all
  rw [he,mul_one]
  exact (min_le_left _ _).trans ((le_add_of_nonneg_right
    (markedCost_bounds u r T Λ (offBand u T a b) O).1).trans
      (le_add_of_nonneg_right (markedCost_bounds _ _ _ _ _ _).1))

lemma win_upper (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (hrt : r ≤ T) (hη : P.real {ω | height u (N ω) T 0 ∉ Icc a (a+b)} ≤ η)
    (δ : unitInterval) (m : ℕ) (Λ : Finset ℤ) :
    (∫ z, winningTotal u r T b m Λ (repeatCandidate (parentRecord N B R) z)
      ∂P.prod (fieldLaw δ)) ≤ (m:ℝ) * (96*(δ:ℝ)^2*((T:ℝ)-r)) + 5*η := by
  let H := parentRecord N B R
  let Q := P.prod (fieldLaw δ)
  let J := fun ω => readBox Λ r T (N ω)
  let S := fun z : Ω × TrialField => boxStop δ u r T (H z.1) (J z.1) z.2
  let A := fun z : Ω × TrialField => accelerated δ u r T (H z.1) (J z.1) z.2
  let O := fun z => (splitPair H z).1
  let F := markedCost u r T Λ (offBand u T a b)
  have mf : Measurable F := markedCost_meas _ _ _ _ (offBand_meas _ _ _ _)
  have hf (p) : 0 ≤ F p ∧ F p ≤ (Λ.card : ℝ) := markedCost_bounds _ _ _ _ _ _
  have hd : IdentDistrib O H Q P := ordinary_distribution h hr δ
  have ho : Integrable (F ∘ O) Q := bounded_test hd.aemeasurable_fst mf hf
  have hs' : Integrable S Q := stop_integrable (clock_readers h hr Λ δ u r T).2.1
  obtain ⟨ha,ha',hc⟩ := compare_trials h hr Λ δ u hrt _ F mf hf
  have ha₀ : Integrable (F ∘ A) Q := ha
  have h₁ : (∫ z, (F ∘ O) z ∂Q) ≤ η :=
    (hd.comp mf).integral_eq.trans_le ((offBand_cost h hr u hrt Λ a b).trans hη)
  have h₂ : (∫ z, (F ∘ A) z ∂Q) ≤ 4*η :=
    ha'.trans (mul_le_mul_of_nonneg_left ((offBand_cost h hr u hrt Λ a b).trans hη)
      (by norm_num))
  have h₃ : (∫ z, S z ∂Q) ≤ 96*(δ:ℝ)^2*((T:ℝ)-r) := hc
  refine le_trans (integral_mono_ae (win_integrable h hr δ u r T b m Λ)
    (((hs'.const_mul (m:ℝ)).add ho).add ha₀) ?_) ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good h.1).2] with z hz
    exact win_cost (p:=H z.1) hz hrt δ u a b m Λ z.2
  · rw [integral_add' ((hs'.const_mul _).add ho) ha₀,integral_add' (hs'.const_mul _) ho,
      integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]

/-- Pass to the limit only in the ordinary edge count. Every
upper bound is uniform in the finite box. -/
lemma meeting_estimate (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (hrt : r ≤ T)
    (hb : 0 ≤ b) (hs : 32*(1+b) ≤ (δ:ℝ) * ((T:ℝ)-r))
    (hη : P.real {ω | height u (N ω) T 0 ∉ Icc a (a+b)} ≤ η) (m : ℕ) :
    let k := (T:ℝ) - (r:ℝ)
    3/4 * P.real {ω | anchorAncestor u r T (N ω) 0 ≠ anchorAncestor u r T (N ω) m} ≤
      Real.exp (-k/2) + ((m:ℝ)*(96*(δ:ℝ)^2*k) + 5*η) := by
  intro k
  have hg := (fitTotal_limit h hr u hrt m).const_mul (3/4)
  apply le_of_tendsto hg
  exact Eventually.of_forall fun Λ =>
    (win_ordinary h hr hrt hb hs u m Λ).trans
      (add_le_add_right (win_upper h hr hrt hη δ m Λ) _)

end TetrominoDeposition.Sh.Meeting.Box
