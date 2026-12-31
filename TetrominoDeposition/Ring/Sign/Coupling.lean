/-
Le Chen. One space for the two rings, with the gain of the prescribed blocks. For T:ring-sign,
Steps 2 to 4: Book, Chapter 13. The hypothesis CutChoice is part of L:jar-cut and is stated in
EveryJar/CutTarget.
-/
module

public import TetrominoDeposition.Ring.Sign.Block

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Ring.Sign

open Graphical EveryJar

variable {L : ℕ} [NeZero L]

instance tick_probability (μ : Measure Mark) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (tickLaw L μ) := by
  unfold tickLaw
  infer_instance

/-- Independent ticks. -/
def ticks (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] :
    Measure (ℕ → Tick L) := Measure.infinitePi fun _ => tickLaw L μ

instance (μ : Measure Mark) [IsProbabilityMeasure μ] : IsProbabilityMeasure (ticks L μ) := by
  unfold ticks
  infer_instance

lemma ticks_iid (μ : Measure Mark) [IsProbabilityMeasure μ] :
    IID (ticks L μ) (tickLaw L μ) id :=
  ⟨measurable_id, iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id),
    fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => tickLaw L μ) i).hasLaw⟩

/-- The letters of the larger ring. -/
def anchors (s₀ : State L) (w : ℕ → Tick L) (i : ℕ) : Letter (L+1) :=
  common (after s₀ (past w i)) (w i)

lemma anchors_iid (μ : Measure Mark) [IsProbabilityMeasure μ] (s₀ : State L) :
    IID (ticks L μ) (letterLaw (L+1) μ) (anchors s₀) :=
  past_iid (ticks_iid μ) (fun l => common (after s₀ l)) fun l => common_law μ (after s₀ l)

lemma ticks_fit {μ : Measure Mark} [IsProbabilityMeasure μ] (ha : Admissible L μ) :
    ∀ᵐ w ∂ticks L μ, ∀ i, Landing.width (w i).2.2 < L := by
  refine ae_all_iff.mpr fun k => ?_
  refine (((ticks_iid μ).2.2 k).ae_iff (p := fun a => Landing.width a.2.2 < L)
    (measurable_of_countable _)).mpr (ae_iff_of_countable.mpr ?_)
  rintro ⟨u, x, g⟩ hg
  apply ha.2 g
  intro he
  exact hg (by rw [tickLaw, letterLaw, ← singleton_prod_singleton, Measure.prod_prod,
    ← singleton_prod_singleton, Measure.prod_prod, he, mul_zero, mul_zero])

lemma keep_holds (hc : CutChoice) {s₀ : State L} {w : ℕ → Tick L}
    (hw : ∀ i, Landing.width (w i).2.2 < L) {J : ℕ} {b : ℤ} (h : Holds (after s₀ (past w J)) b)
    (i : ℕ) : Holds (after s₀ (past w (J+i))) b := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [← add_assoc, after_past]
    exact move_holds hc (hw _) ih

/-- The best site of the larger ring. -/
def top (ξ : ZMod (L+1) → ℤ) : ZMod (L+1) := (Finite.exists_max ξ).choose

omit [NeZero L] in
lemma le_top (ξ : ZMod (L+1) → ℤ) (z : ZMod (L+1)) : ξ z ≤ ξ (top ξ) :=
  (Finite.exists_max ξ).choose_spec z

/-- The prescribed site at step r of the block that starts at J. -/
def aim (s₀ : State L) (g : Mark) (l : List (Tick L)) (J r : ℕ) : ZMod (L+1) :=
  let c := fun j => turn (after s₀ (l.take j)).1 (after s₀ (l.take j)).2.2 g
  if r < L then top (after s₀ (l.take J)).2.1 + r
  else if r < L + (8*L+1) then c (J+r)
  else c (J+L+(8*L+1)) + (r - (L+(8*L+1)) : ℕ)

/-- The ticks that put the prescribed letter on the larger ring. -/
def aimed (s₀ : State L) (g : Mark) (l : List (Tick L)) : Set (Tick L) :=
  {x | common (after s₀ l) x =
    (aim s₀ g l ((10*L+1) * (l.length / (10*L+1))) (l.length % (10*L+1)), g)}

/-- The block number t succeeds. -/
def Good (s₀ : State L) (g : Mark) (t : ℕ) (w : ℕ → Tick L) : Prop :=
  ∀ i, (10*L+1) * t ≤ i → i < (10*L+1) * t + (10*L+1) → w i ∈ aimed s₀ g (past w i)

omit [NeZero L] in
lemma good_letter {s₀ : State L} {g : Mark} {t : ℕ} {w : ℕ → Tick L} (h : Good s₀ g t w) {r : ℕ}
    (hr : r < 10*L+1) : common (after s₀ (past w ((10*L+1)*t+r))) (w ((10*L+1)*t+r)) =
      (aim s₀ g (past w ((10*L+1)*t+r)) ((10*L+1)*t) r, g) := by
  have := h ((10*L+1)*t+r) (by omega) (by omega)
  simpa only [aimed, mem_ofPred_eq, past_length, Nat.mul_add_div (show 0 < 10*L+1 by omega),
    Nat.div_eq_of_lt hr, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] using this

theorem good_gain {s₀ : State L} {g : Mark} (hg : Cell.interacting g) {t : ℕ} {w : ℕ → Tick L}
    (h : Good s₀ g t w) {b : ℤ} (hb : Holds (after s₀ (past w ((10*L+1)*t))) b) :
    Holds (after s₀ (past w ((10*L+1)*t+(10*L+1)))) (b+1) := by
  refine block_gain (s := fun i => after s₀ (past w i)) (x := w) (fun i => after_past _ _ _) hg hb
    (y₀ := top (after s₀ (past w ((10*L+1)*t))).2.1) (le_top _) (fun i hi => ?_) (fun i hi => ?_)
    (fun i hi => ?_)
  · rw [good_letter h (by omega), aim, past_take _ (by omega)]
    simp only [hi, ite_true]
  · rw [add_assoc, good_letter h (by omega), aim]
    simp only [show ¬ L + i < L by omega, show L + i < L + (8*L+1) by omega, ite_true, ite_false,
      past_take w le_rfl]
  · rw [show (10*L+1)*t+L+(8*L+1)+i = (10*L+1)*t+(L+(8*L+1)+i) by ring, good_letter h (by omega),
      aim]
    simp only [show ¬ L+(8*L+1)+i < L by omega, show ¬ L+(8*L+1)+i < L+(8*L+1) by omega, ite_false,
      Nat.add_sub_cancel_left,
      past_take w (show (10*L+1)*t+L+(8*L+1) ≤ (10*L+1)*t+(L+(8*L+1)+i) by omega)]

lemma good_meas (s₀ : State L) (g : Mark) (t : ℕ) : MeasurableSet {w | Good s₀ g t w} := by
  have h (i : ℕ) : MeasurableSet {w : ℕ → Tick L | w i ∈ aimed s₀ g (past w i)} := by
    have := past_event (W := fun w : ℕ → Tick L => w) measurable_id
      {l | ∃ l' x, l = l' ++ [x] ∧ x ∈ aimed s₀ g l'} (i+1)
    convert this using 1
    ext w
    simp only [mem_ofPred_eq, past_succ]
    constructor
    · exact fun h => ⟨_, _, rfl, h⟩
    · rintro ⟨l', x, e, hx⟩
      obtain ⟨rfl, e⟩ := List.append_inj' e rfl
      obtain rfl : w i = x := by simpa using e
      exact hx
  simp only [Good, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => h i

lemma good_mass (μ : Measure Mark) [IsProbabilityMeasure μ] (s₀ : State L) (g : Mark) (t : ℕ) :
    (ticks L μ).real {w | Good s₀ g t w} = (μ.real {g} / ((L:ℝ)+1)) ^ (10*L+1) := by
  have h := block_mass (ticks_iid (L := L) μ) (aimed s₀ g) (((L+1 : ℕ) : ℝ≥0∞)⁻¹ * μ {g})
    ((10*L+1)*t) (10*L+1) fun l _ _ => by
      have e := common_law μ (after s₀ l)
      rw [← letter_point μ (aim s₀ g l ((10*L+1) * (l.length / (10*L+1))) (l.length % (10*L+1))) g,
        ← e.map_eq, Measure.map_apply_of_aemeasurable e.aemeasurable (measurableSet_singleton _)]
      rfl
  have h' : ticks L μ {w | Good s₀ g t w} = (((L+1 : ℕ) : ℝ≥0∞)⁻¹ * μ {g}) ^ (10*L+1) := h
  rw [measureReal_def, h', ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, measureReal_def]
  congr 1
  push_cast
  ring

/-- The number of successful blocks among the first n ticks. -/
def gain (s₀ : State L) (g : Mark) (w : ℕ → Tick L) (n : ℕ) : ℕ := by
  classical
  exact ∑ t ∈ Finset.range (n / (10*L+1)), if Good s₀ g t w then 1 else 0

lemma gain_meas (s₀ : State L) (g : Mark) : Measurable (gain s₀ g) := by
  classical
  refine Measurable.of_eval fun n => ?_
  exact Finset.measurable_fun_sum _ fun t _ =>
    Measurable.ite (good_meas s₀ g t) measurable_const measurable_const

lemma gain_mean (μ : Measure Mark) [IsProbabilityMeasure μ] (s₀ : State L) (g : Mark) (n : ℕ) :
    ∫ w, (gain s₀ g w n : ℝ) ∂ticks L μ =
      ((n / (10*L+1) : ℕ) : ℝ) * (μ.real {g} / ((L:ℝ)+1)) ^ (10*L+1) := by
  classical
  have e (w : ℕ → Tick L) : (gain s₀ g w n : ℝ) = ∑ t ∈ Finset.range (n / (10*L+1)),
      {w | Good s₀ g t w}.indicator (1 : (ℕ → Tick L) → ℝ) w := by
    simp only [gain, Nat.cast_sum, indicator_apply, mem_ofPred_eq, Pi.one_apply]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  simp_rw [e]
  have hi (t : ℕ) : Integrable ({w | Good s₀ g t w}.indicator (1 : (ℕ → Tick L) → ℝ)) (ticks L μ) :=
    (integrable_const (1:ℝ)).indicator (good_meas s₀ g t)
  rw [integral_finsetSum _ fun t _ => hi t]
  simp only [integral_indicator_one (good_meas s₀ g _), good_mass, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

theorem gain_holds (hc : CutChoice) {s₀ : State L} {g : Mark} (hg : Cell.interacting g)
    {w : ℕ → Tick L} (hw : ∀ i, Landing.width (w i).2.2 < L) (h : Holds s₀ 0) (n : ℕ) :
    Holds (after s₀ (past w n)) (gain s₀ g w n) := by
  classical
  let B : ℕ → ℕ := fun q => ∑ t ∈ Finset.range q, if Good s₀ g t w then 1 else 0
  have blocks (q : ℕ) : Holds (after s₀ (past w ((10*L+1)*q))) (B q) := by
    induction q with
    | zero => simpa [B, after, past] using h
    | succ q ih =>
      rw [mul_add, mul_one]
      by_cases hq : Good s₀ g q w
      · have e : B (q+1) = B q + 1 := by
          simp only [B, Finset.sum_range_succ, hq, ite_true]
        rw [e, Nat.cast_add, Nat.cast_one]
        exact good_gain hg hq ih
      · have e : B (q+1) = B q := by
          simp only [B, Finset.sum_range_succ, hq, ite_false, add_zero]
        rw [e]
        exact keep_holds hc hw ih (10*L+1)
  have := keep_holds hc hw (blocks (n / (10*L+1))) (n % (10*L+1))
  rwa [Nat.div_add_mod] at this

/-- The comparison of T:ring-sign, given the choice of the winner in L:jar-cut. -/
theorem coupling_of_cut (hc : CutChoice) : RingCouplingTarget := by
  intro L _ μ _ ha g _ hg η ξ ⟨k, hk⟩
  let s₀ : State L := (η, ξ, k)
  refine ⟨ℕ → Tick L, inferInstance, ticks L μ, inferInstance, anchors s₀, id, gain s₀ g,
    anchors_iid μ s₀, ticks_iid μ, gain_meas s₀ g, ?_, fun n => (gain_mean μ s₀ g n).ge⟩
  filter_upwards [ticks_fit ha] with w hw n
  have := gain_holds hc hg hw (s₀ := s₀) hk n
  refine ⟨(after s₀ (past w n)).2.2, ?_⟩
  rw [Holds, after_small, after_large] at this
  exact this

end TetrominoDeposition.Ring.Sign
