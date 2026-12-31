/-
Le Chen. Many terminal sites from one prescribed pair, uniformly in the fraction. Book,
L:power-many. Two output sites are enough for a whole interval, and the first high site is
chosen from the clocks before the connection starts.
-/
module

public import TetrominoDeposition.Mix.JoinTarget
public import TetrominoDeposition.Mix.SpeedJunction
public import TetrominoDeposition.Cell.ManyControl
public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Ages.KernelLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}

lemma slab_span (X : Diagram S) (t s : ℝ) :
    X.slab t s = spanWindow (X.physical t) (X.physical s) := by
  apply Subtype.ext
  simp [Diagram.slab,moveWindow,initialWindow,spanWindow,add_comm]

/-- The sticky event is the physical one, almost surely. -/
lemma unjoined_physical (X : Diagram S) (t s : ℝ) (x y : ℤ) (b : ℝ) :
    unjoined X t s x y b =ᵐ[X.law] joinFailure X.N X.B (X.physical t) (X.physical s) x y
      ((b + X.drift * s) / X.d) := by
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [X.kernel_search] with ω hn
  have hd := X.d_pos
  change (¬ _) ↔ (¬ _)
  apply not_congr
  have hw : (X.slab t s).val.1 = X.physical t ∧
      (X.slab t s).val.2 = X.physical t + X.physical s := by
    simp [Diagram.slab,moveWindow,initialWindow,add_comm]
  have le : X.physical t ≤ X.physical t + X.physical s := le_self_add
  constructor
  · rintro ⟨q,⟨k,hk,rfl⟩,hb⟩
    rw [hw.1,hw.2] at hk
    refine ⟨k,((passage_coe hn.1 le).1 hk).1,?_⟩
    rw [div_le_iff₀ hd]
    linarith
  · rintro ⟨k,hk,hb⟩
    have hg := (show (weightsAt _ _ _ _ x y).Nonempty from ⟨k,hk⟩).isGreatest_csSup
      (weights_finite (b := marks (X.B ω)) hn.1 le)
    refine ⟨_,⟨_,by rw [hw.1,hw.2]; exact (passage_coe hn.1 le).2 hg,rfl⟩,?_⟩
    have h1 : (k:ℝ) ≤ _ := Int.cast_le.2 (hg.2 hk)
    rw [div_le_iff₀ hd] at hb
    have h2 := mul_le_mul_of_nonneg_left h1 hd.le
    linarith

/-- Some site in G has a score above c. -/
def raised (X : Diagram S) (t s w : ℝ) (G : ℤ → Prop) (c : ℝ) : Set S :=
  {ω | ∃ z, G z ∧ c < X.score t s w z ω}

lemma raised_physical (X : Diagram S) (t s w : ℝ) (G : ℤ → Prop) (c : ℝ) :
    raised X t s w G c = highOutputs X.N X.B (X.physical t) (X.physical s) (w/X.d) G
      ((c + X.drift*s)/X.d) := by
  ext ω
  refine exists_congr fun z => and_congr_right fun _ => ?_
  rw [Diagram.score,slab_span,div_lt_iff₀ X.d_pos,lt_sub_iff_add_lt,mul_comm X.d]

/-- A high site, then a path of nearly the best value, makes the later output high. -/
lemma raised_later {ω : S} (hn : good (X.N ω)) (hx : exactDepth (X.N ω)) {t s w a C e : ℝ}
    {x y : ℤ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hc : s*X.speed w + (C+2)*e < X.score t s w x ω)
    (hl : tiltLoss X.speed a s ((x:ℝ)-y) w ≤ e)
    (hj : ω ∉ unjoined X (t+s) s x y (bestValue X.speed a s ((x:ℝ)-y) - C*e)) :
    e < X.score t (s+s) w y ω - (s+s)*X.speed w := by
  obtain ⟨q,hq,hb⟩ := not_not.mp hj
  obtain ⟨z,hz⟩ := Diagram.score_winner (X := X) hn hx t s w x
  have hq' : X.HasScore (t+s) s w x y ω (q+w*((x:ℝ)-y)) := by
    obtain ⟨k,hk,rfl⟩ := hq
    exact ⟨k,hk,by ring⟩
  obtain ⟨Q,hQ,hQ'⟩ := hz.join hq' hn ht hs hs
  have h := hQ.le_score hn hx
  unfold tiltLoss objective at hl
  linarith

/-- One output, by the envelope over the doubled duration. -/
lemma later_bound {H : TailParameters} {a q s w e : ℝ} (hH : H.Valid) (hq : 0 ≤ q)
    (hk : H.K ∈ Usable X H a q) (hs : 1 ≤ s) (hw : |w| < a) (he : 0 < e) (t : ℝ) (y : ℤ) :
    X.law.real {ω | e < X.score t (s+s) w y ω - (s+s)*X.speed w} ≤
      (2*(envelope H X.speed a w s e/e))^q := by
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  have h2 : 1 ≤ s+s := by linarith
  have hb := hk.2 (s+s) h2 w hw y e he
  have hm : MeasurableSet {z : ℝ | e < |z - (s+s)*X.speed w|} :=
    measurableSet_lt measurable_const
      (show Measurable (fun z : ℝ => |z - (s+s)*X.speed w|) by fun_prop)
  have hl := congrArg ENNReal.toReal
    (((X.score_law Speed.lineInput t (s+s) w y).trans
      (X.score_law Speed.lineInput 0 (s+s) w y).symm).measure_mem_eq hm)
  have hab : {ω | e < X.score t (s+s) w y ω - (s+s)*X.speed w} ⊆
      {ω | e < |X.score t (s+s) w y ω - (s+s)*X.speed w|} :=
    fun ω hω => (show e < _ from hω).trans_le (le_abs_self _)
  refine (measureReal_mono hab).trans (hl.trans_le (hb.trans ?_))
  have hd := double_envelope (s := ⟨s,by linarith⟩) hH hv (fun y => (hsym y).1) hw hs he
  have h0 := envelope_nonneg hH hw (by linarith : 0 < s+s) X.speed e
  refine Real.rpow_le_rpow (div_nonneg h0 he.le) ?_ hq
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hd he.le

/-- `Cell.Chord.two_output_test` in sticky units, with the constant C of the connection. -/
lemma two_later {t s w a C e D B : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (G : ℤ → Prop) (F : ℤ → ℤ)
    (y : ℤ) (hD : 0 ≤ D)
    (hF : ∀ z, G z → (F z = y ∨ F z = y+1) ∧ tiltLoss X.speed a s ((z:ℝ)-F z) w ≤ e)
    (hlink : ∀ z i : ℤ, tiltLoss X.speed a s ((z:ℝ)-i) w ≤ e →
      X.law.real (unjoined X (t+s) s z i (bestValue X.speed a s ((z:ℝ)-i) - C*e)) ≤ D)
    (hscore : ∀ i, X.law.real {ω | e < X.score t (s+s) w i ω - (s+s)*X.speed w} ≤ B) :
    X.law.real (raised X t s w G (s*X.speed w + (C+2)*e)) ≤ D+2*B := by
  obtain ⟨J,hi,hm,hj⟩ := choose_high_site X.clocks (X.physical t) (X.physical s) (w/X.d) G
    ((s*X.speed w + (C+2)*e + X.drift*s)/X.d)
  rw [← raised_physical] at hj
  let U := fun z : ℤ => bestValue X.speed a s ((z:ℝ)-F z) - C*e
  let V := fun z : ℤ => (U z + X.drift*s)/X.d
  rw [← X.physical_add ht hs] at hi
  have hf := future_site_bound (s := X.physical s) X.clocks hi hm G F V hD (fun z h => by
    rw [← measureReal_congr (unjoined_physical X (t+s) s z (F z) (U z))]
    exact hlink z _ (hF z h).2)
  let A := fun i => {ω | e < X.score t (s+s) w i ω - (s+s)*X.speed w}
  have h₂ : X.law.real (A y ∪ A (y+1)) ≤ 2*B :=
    (measureReal_union_le _ _).trans (by rw [two_mul]; exact add_le_add (hscore _) (hscore _))
  refine le_trans (real_event_le ?_) ((measureReal_union_le _ _).trans (add_le_add hf h₂))
  have hu := ae_all_iff.mpr fun z => (unjoined_physical X (t+s) s z (F z) (U z)).mem_iff
  filter_upwards [X.kernel_search,hj,hu] with ω hn hw hu hh
  obtain ⟨hg,hh'⟩ := hw hh
  by_cases h : ω ∈ joinFailure X.N X.B (X.physical (t+s)) (X.physical s) (J ω) (F (J ω)) (V (J ω))
  · exact .inl ⟨hg,h⟩
  have hc : s*X.speed w + (C+2)*e < X.score t s w (J ω) ω := by
    rw [Diagram.score,slab_span,lt_sub_iff_add_lt,mul_comm X.d]
    exact (div_lt_iff₀ X.d_pos).mp hh'
  have he : ω ∈ A (F (J ω)) := raised_later hn.1 hn.2 ht hs hc (hF _ hg).2 (mt (hu _).mp h)
  rcases (hF _ hg).1 with h₁|h₁
  · rw [h₁] at he
    exact .inr (.inl he)
  rw [h₁] at he
  exact .inr (.inr he)

lemma many_sum {C r q τ T : ℝ} (hC : 1 ≤ C) (hr : 0 ≤ r) (hq : 8 ≤ q) (hτ : τ ≤ 1) (hT : 1 ≤ T) :
    C*(C*r*(1+1)^τ)^q + T^(-10*q) + 2*(2*r)^q ≤ (2*C*(C+2)*r)^q + T^(-5*q) := by
  have hq' : 0 ≤ q := by linarith
  have h1 : (1+1:ℝ)^τ ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 1+1) hτ).trans ?_
    rw [Real.rpow_one]; norm_num
  have h2 : (C*r*(1+1)^τ)^q ≤ (2*C*r)^q := by
    refine Real.rpow_le_rpow (by positivity) ?_ hq'
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C*r)]
  have h3 : (2*r)^q ≤ (2*C*r)^q := by
    refine Real.rpow_le_rpow (by positivity) ?_ hq'
    nlinarith
  have h4 : C+2 ≤ (C+2)^q := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ C+2) (by linarith : 1 ≤ q)
  have h5 : (2*C*(C+2)*r)^q = (C+2)^q*(2*C*r)^q := by
    rw [← Real.mul_rpow (by linarith) (by positivity)]
    congr 1
    ring
  have h6 : T^(-10*q) ≤ T^(-5*q) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have h7 : 0 ≤ (2*C*r)^q := by positivity
  rw [h5]
  nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hC),
    mul_le_mul_of_nonneg_right h4 h7]

theorem many_of_join (hJ : UniformJoin.{v}) : UniformMany.{v} := by
  intro b hb
  obtain ⟨C,hC,hJ⟩ := hJ b hb
  refine ⟨2*C*(C+2),by nlinarith,fun q hq => ?_⟩
  obtain ⟨T₁,hT₁,hJ⟩ := hJ q hq
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp (tp_grows (by norm_num : (0:ℝ) < 480) b)
  refine ⟨max T₁ T₂,hT₁.trans (le_max_left _ _),?_⟩
  intro S _ X a ha T hT H hH hr hp hk t s w e ht hw hρ hs hs' he he' x F
  have hT1 := hT₁.trans ((le_max_left _ _).trans hT)
  have hs1 : 1 ≤ s := (Real.one_le_rpow hT1 (by norm_num)).trans hs
  have hs0 := zero_le_one.trans hs1
  have hbe : b ≤ e := by
    have h := hT₂ T ((le_max_right _ _).trans hT)
    rw [tp,show (480:ℝ)/1000 = 48/100 by norm_num] at h
    exact h.trans he
  have hae := ha.2.1.trans hbe
  have he0 : 0 < e := by linarith
  let G := fun z : ℤ => (z:ℝ) ∈ Icc x (x + width X.speed a s w e)
  have hF : F = raised X t s w G (s*X.speed w + 2*C*(C+2)*e) := rfl
  refine ⟨?_,?_⟩
  · rw [hF,raised_physical]
    exact high_outputs_meas X.clocks _ _ _ _ _
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  obtain ⟨y,g,hg⟩ := two_outputs (s := ⟨s,hs0⟩) hv (fun y => (hsym y).1) hw
    (zero_lt_one.trans_le hs1) hae x
  have h0 := envelope_nonneg hH hw (zero_lt_one.trans_le hs1) X.speed e
  let r := envelope H X.speed a w s e/e
  have hr0 : 0 ≤ r := div_nonneg h0 he0.le
  have hsub : F ⊆ raised X t s w G (s*X.speed w + (C+2)*e) := by
    rintro ω ⟨z,hz,hz'⟩
    refine ⟨z,hz,lt_of_le_of_lt ?_ hz'⟩
    have : (C+2)*e ≤ 2*C*(C+2)*e := by
      have h1 : C+2 ≤ 2*C*(C+2) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 he0.le
    linarith
  have hlink : ∀ z i : ℤ, tiltLoss X.speed a s ((z:ℝ)-i) w ≤ e →
      X.law.real (unjoined X (t+s) s z i (bestValue X.speed a s ((z:ℝ)-i) - C*e)) ≤
        C*(C*r*(1+1)^(H.τ+H.ε))^q + T^(-10*q) := by
    intro z i hl
    have h := (hJ S X a ha T ((le_max_left _ _).trans hT) H hH hr hp hk (t+s) s w e e
      (add_nonneg ht hs0) hw hρ
      ((Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)).trans hs) (by linarith)
      ((Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)).trans he) he' he0.le he'
      (le_mul_of_one_le_left he0.le (Real.one_le_rpow hT1 (by norm_num))) z i hl).2
    rwa [div_self he0.ne'] at h
  refine (measureReal_mono hsub).trans ((two_later ht hs0 G g y (by positivity) hg hlink
    (fun i => later_bound hH (by linarith) hk hs1 hw he0 t i)).trans ?_)
  exact many_sum hC hr0 hq hr hT1

end TetrominoDeposition.Mix
