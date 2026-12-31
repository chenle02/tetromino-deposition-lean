/-
Le Chen. Two paths meet, from any gain that grows with the accepted proposals. The gain and
the set of bad paths are arguments, so that one estimate serves every sticky fraction. Book,
Chapter 13.
-/
module

public import TetrominoDeposition.Cell.MeetingEstimate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell Retention

/-- The gain at each output and the outputs with a bad path. The tail is conditional on the
ordinary history; the gain is needed only when the density does not stop. -/
structure Reward {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (B R : Ω → Bits) (α β δ : unitInterval) (u : ℝ) (r T : Time) (b c : ℝ)
    (G : ℤ → RepeatInput → ℕ) (E : ℤ → Set ParentHistory) : Prop where
  gain_meas : ∀ i, Measurable (G i)
  bad_meas : ∀ i, MeasurableSet (E i)
  bad_cost : ∀ Λ : Finset ℤ, (∫ ω, markedCost u r T Λ E (parentRecord N B R ω) ∂P) ≤ c
  tail : ∀ O : ParentHistory, good O.1.1 → allowedMarks α β O → ∀ i,
    ancestor u r T O i = 0 → O ∉ E i →
    (P.prod (coinLaw δ)).real
      {z | (G i ((O,parentRecord N B R z.1),z.2) : ℝ) ≤ b} ≤ 1/4
  gain : ∀ (Λ : Finset ℤ) (p : ParentHistory), 0 ∈ Λ → good p.1.1 → ∀ x : TrialField,
    let J := readBox Λ r T p.1.1
    let O := maskedHistory p (keepMask x) true
    let A := accelerated δ u r T p J x
    boxStop δ u r T p J x = 0 → ∀ i, ancestor u r T O i = 0 →
      (∀ z ∈ readVisits u r T i O, z.1 ∈ Λ) →
      ancestor u r T A i = 0 ∧
      lineValue u O T i + G i (proposalData p x) ≤ lineValue u A T i

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval} {r T : Time}
  {u a b c η : ℝ} {m : ℕ} {Λ : Finset ℤ} {i : ℤ} {O : ParentHistory} {p : ParentHistory}
  {x : TrialField} {G : ℤ → RepeatInput → ℕ} {E : ℤ → Set ParentHistory}

def rewardEdge (G : ℤ → RepeatInput → ℕ) (E : ℤ → Set ParentHistory)
    (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) : Set RepeatInput :=
  {p | p.1.1 ∈ fitting u r T m Λ i ∧ p.1.1 ∉ E i ∧ b < (G i p : ℝ)}

def rewardTotal (G : ℤ → RepeatInput → ℕ) (E : ℤ → Set ParentHistory)
    (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (p : RepeatInput) : ℝ :=
  min (m:ℝ) (∑ i ∈ Λ, eventUnit (p ∈ rewardEdge G E u r T b m Λ i))

lemma rewardEdge_meas (hG : ∀ i, Measurable (G i)) (hE : ∀ i, MeasurableSet (E i))
    (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    MeasurableSet (rewardEdge G E u r T b m Λ i) :=
  ((fitting_meas u r T m Λ i).preimage measurable_fst.fst).inter
    (((hE i).compl.preimage measurable_fst.fst).inter
      (measurableSet_lt measurable_const
        ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp (hG i))))

lemma rewardTotal_meas (hG : ∀ i, Measurable (G i)) (hE : ∀ i, MeasurableSet (E i))
    (u : ℝ) (r T : Time) (b : ℝ) (m : ℕ) (Λ : Finset ℤ) :
    Measurable (rewardTotal G E u r T b m Λ) :=
  measurable_const.min (Finset.measurable_fun_sum _ fun _ _ =>
    eventUnit_meas (rewardEdge_meas hG hE _ _ _ _ _ _ _))

lemma rewardTotal_nonneg (p : RepeatInput) : 0 ≤ rewardTotal G E u r T b m Λ p :=
  le_min (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => (eventUnit_bounds _).1)

lemma rewardTotal_int {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {f : S → RepeatInput} (hf : Measurable f)
    (hG : ∀ i, Measurable (G i)) (hE : ∀ i, MeasurableSet (E i)) (u : ℝ) (r T : Time) (b : ℝ)
    (m : ℕ) (Λ : Finset ℤ) :
    Integrable (fun z => rewardTotal G E u r T b m Λ (f z)) Q := by
  refine Integrable.of_bound
    ((rewardTotal_meas hG hE _ _ _ _ _ _).comp hf).aestronglyMeasurable m ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (rewardTotal_nonneg _)]
  exact min_le_left _ _

lemma rewardTotal_eq {p : RepeatInput} (hf : fitTotal u r T m Λ p.1.1 ≤ (m:ℝ)) (b : ℝ) :
    rewardTotal G E u r T b m Λ p =
      ∑ i ∈ Λ, eventUnit (p ∈ rewardEdge G E u r T b m Λ i) := by
  refine min_eq_right (le_trans (Finset.sum_le_sum ?_) hf)
  intro i _
  by_cases h : p ∈ rewardEdge G E u r T b m Λ i
  · simp [eventUnit,h,h.1]
  rw [show eventUnit (p ∈ rewardEdge G E u r T b m Λ i) = 0 from ite_eq_right h]
  exact (eventUnit_bounds _).1

namespace Reward

lemma term (w : Reward P N B R α β δ u r T b c G E) (h : MarkedClocks α P N B)
    (hr : Priorities β P N B R) (ho : good O.1.1) (hm : allowedMarks α β O)
    (m : ℕ) (Λ : Finset ℤ) (i : ℤ) :
    3/4 * eventUnit (O ∈ fitting u r T m Λ i) ≤
      eventUnit (readAncestor u r T O i = 0 ∧ O ∈ E i) +
      ∫ z, eventUnit (repeatAgainst (parentRecord N B R) O z ∈ rewardEdge G E u r T b m Λ i)
        ∂P.prod (coinLaw δ) := by
  let H := parentRecord N B R
  let Q := P.prod (coinLaw δ)
  let W := {z | repeatAgainst H O z ∈ rewardEdge G E u r T b m Λ i}
  have mw : MeasurableSet W := (rewardEdge_meas w.gain_meas w.bad_meas u r T b m Λ i).preimage
    (repeatAgainst_meas (parentRecord_meas h hr) O)
  have he : 0 ≤ ∫ z, eventUnit (repeatAgainst H O z ∈ rewardEdge G E u r T b m Λ i) ∂Q :=
    integral_nonneg fun _ => (eventUnit_bounds _).1
  have hu := (eventUnit_bounds (readAncestor u r T O i = 0 ∧ O ∈ E i)).1
  by_cases hi : O ∈ fitting u r T m Λ i
  · rw [show eventUnit (O ∈ fitting u r T m Λ i) = 1 from ite_eq_left hi,mul_one]
    by_cases hl : O ∈ E i
    · rw [show eventUnit (readAncestor u r T O i = 0 ∧ O ∈ E i) = 1 from ite_eq_left ⟨hi.1,hl⟩]
      linarith
    refine le_trans ?_ (le_add_of_nonneg_left hu)
    have hx : ancestor u r T O i = 0 := by
      rw [← readAncestor_eq (p:=O) ho]
      exact hi.1
    have hw : Q.real Wᶜ ≤ 1/4 := by
      refine le_trans (measureReal_mono fun z hz => ?_) (w.tail O ho hm i hx hl)
      exact le_of_not_gt fun hg => hz ⟨hi,hl,hg⟩
    rw [measureReal_compl mw,probReal_univ] at hw
    change 3/4 ≤ ∫ z, eventUnit (z ∈ W) ∂Q
    rw [eventUnit_mean (q:=fun z => z ∈ W) mw]
    change 3/4 ≤ Q.real W
    linarith
  rw [show eventUnit (O ∈ fitting u r T m Λ i) = 0 from ite_eq_right hi,mul_zero]
  exact add_nonneg hu he

lemma given (w : Reward P N B R α β δ u r T b c G E) (h : MarkedClocks α P N B)
    (hr : Priorities β P N B R) (ho : good O.1.1) (hm : allowedMarks α β O)
    (m : ℕ) (Λ : Finset ℤ)
    (hd : (descendants u r T O).Finite ∧ OrdConnected (descendants u r T O)) :
    3/4 * fitTotal u r T m Λ O ≤ markedCost u r T Λ E O +
      ∫ z, rewardTotal G E u r T b m Λ (repeatAgainst (parentRecord N B R) O z)
        ∂P.prod (coinLaw δ) := by
  have hw (z : Ω × Bits) :
      rewardTotal G E u r T b m Λ (repeatAgainst (parentRecord N B R) O z) =
      ∑ i ∈ Λ, eventUnit
        (repeatAgainst (parentRecord N B R) O z ∈ rewardEdge G E u r T b m Λ i) :=
    rewardTotal_eq (p:=repeatAgainst (parentRecord N B R) O z)
      (fitTotal_bounds ho hd.1 hd.2 m Λ).2 b
  simp_rw [hw]
  rw [integral_finsetSum _ (fun i _ => eventUnit_int
      ((rewardEdge_meas w.gain_meas w.bad_meas u r T b m Λ i).preimage
        (repeatAgainst_meas (parentRecord_meas h hr) O))),
    markedCost,← Finset.sum_add_distrib,fitTotal,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => w.term h hr ho hm m Λ i

lemma average (w : Reward P N B R α β δ u r T b c G E) (h : MarkedClocks α P N B)
    (hr : Priorities β P N B R) (m : ℕ) (Λ : Finset ℤ) :
    let H := parentRecord N B R
    3/4 * (∫ ω, fitTotal u r T m Λ (H ω) ∂P) ≤ c +
      ∫ z, rewardTotal G E u r T b m Λ (repeatCandidate H z) ∂P.prod (fieldLaw δ) := by
  intro H
  let W := fun z => rewardTotal G E u r T b m Λ (repeatCopies H z)
  let L := P.prod (coinLaw δ)
  let F := markedCost u r T Λ E
  have mh : Measurable H := parentRecord_meas h hr
  have hi : Integrable W (P.prod L) :=
    rewardTotal_int (repeatCopies_meas mh) w.gain_meas w.bad_meas _ _ _ _ _ _
  have hg : Integrable (F ∘ H) P :=
    bounded_test mh.aemeasurable (markedCost_meas u r T Λ w.bad_meas)
      (markedCost_bounds _ _ _ _ _)
  have hp : Integrable (fun ω => 3/4 * fitTotal u r T m Λ (H ω)) P :=
    (fitTotal_int h hr u r T m Λ).const_mul _
  have hh := (repeat_distribution h hr δ).comp
    (rewardTotal_meas w.gain_meas w.bad_meas u r T b m Λ)
  refine le_trans ?_ (congrArg (fun x => c + x) hh.integral_eq.symm).le
  change _ ≤ c + ∫ z, W z ∂P.prod L
  rw [← integral_const_mul,integral_prod _ hi]
  refine le_trans ?_ (add_le_add_left (w.bad_cost Λ) _)
  change _ ≤ (∫ ω, (F ∘ H) ω ∂P) + (∫ ω, ∫ z, W (ω,z) ∂L ∂P)
  rw [← integral_add hg hi.integral_prod_left]
  apply integral_mono_ae hp (hg.add hi.integral_prod_left)
  filter_upwards [(depth_and_good h.1).2,possible_marks h hr,descendants_finite h hr u r T]
    with ω hw hm hd
  exact w.given (O:=H ω) h hr hw hm m Λ hd

lemma split (w : Reward P N B R α β δ u r T b c G E) (hp : good p.1.1) (h₀ : 0 ∈ Λ)
    (m : ℕ) (a : ℝ) (x : TrialField) :
    let J := readBox Λ r T p.1.1
    let O := maskedHistory p (keepMask x) true
    let A := accelerated δ u r T p J x
    let F := markedCost u r T Λ (offBand u T a b)
    rewardTotal G E u r T b m Λ (proposalData p x) ≤
      (m:ℝ) * boxStop δ u r T p J x + F O + F A := by
  intro J O A F
  have hO := (markedCost_bounds u r T Λ (offBand u T a b) O).1
  have hA := (markedCost_bounds u r T Λ (offBand u T a b) A).1
  by_cases hs : boxStop δ u r T p J x = 0
  · rw [hs,mul_zero,zero_add]
    have ho : good O.1.1 := masked_good (p:=p) hp _ _
    have ha : good A.1.1 := masked_good (p:=p) hp _ _
    refine (min_le_right _ _).trans ?_
    unfold F markedCost
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => eventUnit_split fun hw => ?_
    have hf : O ∈ fitting u r T m Λ i := hw.1
    have hi : ancestor u r T O i = 0 := by
      rw [← readAncestor_eq (p:=O) ho]
      exact hf.1
    have hb : b < (G i (proposalData p x) : ℝ) := hw.2.2
    obtain ⟨h₁,h₂⟩ := w.gain Λ p h₀ hp x hs i hi hf.2.2
    change lineValue u O T i + _ ≤ lineValue u A T i at h₂
    have he : lineValue u O T i - u*i + b < lineValue u A T i - u*i := by linarith
    rw [readAncestor_eq (p:=O) ho,readAncestor_eq (p:=A) ha]
    exact (disjoint_band (a:=a) he).imp (fun h => ⟨hi,h⟩) (fun h => ⟨h₁,h⟩)
  have he : boxStop δ u r T p J x = 1 := by
    unfold boxStop at hs ⊢
    split <;> simp_all
  rw [he,mul_one]
  exact (min_le_left _ _).trans ((le_add_of_nonneg_right hO).trans (le_add_of_nonneg_right hA))

lemma upper (w : Reward P N B R α β δ u r T b c G E) (h : MarkedClocks α P N B)
    (hr : Priorities β P N B R) (hrt : r ≤ T) (h₀ : 0 ∈ Λ)
    (hη : P.real {ω | lineValue u (parentRecord N B R ω) T 0 ∉ Icc a (a+b)} ≤ η) (m : ℕ) :
    (∫ z, rewardTotal G E u r T b m Λ (repeatCandidate (parentRecord N B R) z)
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
  obtain ⟨_,_,hs,hc,_,he⟩ := clockApplication.2 Λ r T hrt u α β δ Ω P N B R h hr
  have hs' : Integrable S Q := hs
  obtain ⟨ha,ha'⟩ := he _ _ mf hf
  have ha₀ : Integrable (F ∘ A) Q := ha
  have h₁ : (∫ z, (F ∘ O) z ∂Q) ≤ η :=
    (hd.comp mf).integral_eq.trans_le ((offBand_cost h hr u r T Λ a b).trans hη)
  have h₂ : (∫ z, (F ∘ A) z ∂Q) ≤ 4*η :=
    ha'.trans (mul_le_mul_of_nonneg_left ((offBand_cost h hr u r T Λ a b).trans hη)
      (by norm_num))
  have h₃ : (∫ z, S z ∂Q) ≤ 96*(δ:ℝ)^2*((T:ℝ)-r) := hc
  have hw : Integrable (fun z => rewardTotal G E u r T b m Λ (repeatCandidate H z)) Q :=
    rewardTotal_int (proposalLaw α β δ Ω P N B R h hr).measurable
      w.gain_meas w.bad_meas _ _ _ _ _ _
  refine le_trans (integral_mono_ae hw (((hs'.const_mul (m:ℝ)).add ho).add ha₀) ?_) ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (depth_and_good h.1).2] with z hz
    exact w.split (p:=H z.1) hz h₀ m a z.2
  · rw [integral_add' ((hs'.const_mul _).add ho) ha₀,integral_add' (hs'.const_mul _) ho,
      integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]

/-- The meeting estimate for a general gain. -/
theorem meeting (w : Reward P N B R α β δ u r T b c G E) (h : MarkedClocks α P N B)
    (hr : Priorities β P N B R) (hrt : r ≤ T)
    (hη : P.real {ω | lineValue u (parentRecord N B R ω) T 0 ∉ Icc a (a+b)} ≤ η) (m : ℕ) :
    let H := parentRecord N B R
    3/4 * P.real {ω | ancestor u r T (H ω) 0 ≠ ancestor u r T (H ω) m} ≤
      c + ((m:ℝ)*(96*(δ:ℝ)^2*((T:ℝ)-r)) + 5*η) := by
  intro H
  have hg := (fitTotal_limit h hr u r T m).const_mul (3/4)
  apply le_of_tendsto hg
  filter_upwards [eventually_ge_atTop ({0} : Finset ℤ)] with Λ hΛ
  exact (w.average h hr m Λ).trans
    (add_le_add_right (w.upper h hr hrt (hΛ (Finset.mem_singleton_self 0)) hη m) _)

end Reward

end TetrominoDeposition.Mix
