/-
Le Chen. The lower bound for the gain along a sequence of diagrams. The
proofs are those of the library at one diagram; the diagram, its limit and its clocks now
depend on the index of the sequence. Book, Chapter 14, L:power-record-slope. First text
generated from GapSlopeTimePoint, GapRowEvents, GapNet, GapSteerHigh, GapHighCost, GapMarkov,
GapSlopeTimeTest, GapSlopeTime, GapUniform, GapTest, GapLowerFiber, GapLower.
-/
module

public import TetrominoDeposition.Mix.GapThresholds
public import TetrominoDeposition.Ages.GapLower
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.GapFamily

open Ages Ages.Diagram Graphical Cell
open Ages.Diagram.GapRow (after time_scale)

universe v

variable {cap t s b D δ ε η A β u M : ℝ} {n k : ℕ} {i : ℤ} {pos : Bool} (Y : GapFamily.{v} cap)

lemma dev_measurable (n : ℕ) (i : ℤ) :
    Measurable (fun P => Y.dev n P i) := by
  have hs : Measurable (Y.S n) := (measurable_pi_apply _).div_const _
  exact (measurable_pi_apply i).sub ((hs.mul_const _).mul_const _)

lemma point_law (hA : 1 ≤ A) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      ∀ F : Profile ℝ × (Y.Ω n) → Profile ℝ, HasLaw F (Y.ν n) ((Y.ν n).prod (Y.X n).law) →
      ((Y.ν n).prod (Y.X n).law).real {z | ε*Y.B n < |Y.dev n (F z) i|} ≤ ε := by
  filter_upwards [Y.point A hA ε he] with n h
  intro i hi F hF
  have hm : MeasurableSet {P | ε*Y.B n < |Y.dev n P i|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (Y.dev_measurable n i))
  exact (hF.measureReal_eq hm).trans_le (h i hi)

lemma time_site {k : ℕ} (hk : 1 ≤ (k:ℝ)) (n : ℕ) :
    ∃ i : ℤ, |(i:ℝ)| ≤ k*Y.W n ∧ (k:ℝ)/2 * Y.B n ≤ (i:ℝ)*Y.H n := by
  refine ⟨(k:ℤ)*2^(Y.level n),?_,?_⟩
  · push_cast
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Y.lower n) (Nat.cast_nonneg k)
  · push_cast
    rw [← Y.WH n,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ((Y.G n).H_pos (Y.one n)).le
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Y.upper n).le.trans_eq (mul_comm _ _)) (zero_le_one.trans hk)

def high (n : ℕ) (A ε : ℝ) : Set (Profile ℝ) :=
  {P | ∃ i : ℤ, |(i:ℝ)| ≤ A*Y.W n ∧ ε*Y.B n < Y.dev n P i}

lemma S_measurable (n : ℕ) : Measurable (Y.S n) :=
  (measurable_pi_apply _).div_const _

lemma high_measurable (n : ℕ) (A ε : ℝ) : MeasurableSet (Y.high n A ε) := by
  simp only [high,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (Y.dev_measurable n i))

/-- The integer index set is fixed before taking the record limit. -/
lemma window_net {ρ : ℝ} (hρ : 0 < ρ) (hA : 1 ≤ A) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∃ F : Finset ℤ,
      (∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n → ∃ j ∈ F, |(j:ℝ)| ≤ (A+1)*Y.W n ∧
        |(i:ℝ)-j| ≤ ρ*Y.W n) ∧
      ∀ t : ℝ, 0 ≤ t → ((Y.ν n).prod (Y.X n).law).real
        {z | ∃ j ∈ F, |(j:ℝ)| ≤ (A+1)*Y.W n ∧ ε*Y.B n < |Y.dev n (after (Y.X n) t z) j|} ≤ δ := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (1/ρ) (show (1:ℝ) < 2 from one_lt_two)
  have hJ' : 1 ≤ ρ*(2:ℝ)^J := (div_le_iff₀' hρ).mp hJ.le
  let L := 2*A*(2:ℝ)^J+1
  let I := Finset.Icc ⌈-L⌉ ⌊L⌋
  let η := δ/((I.card:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  have ha : 1 ≤ A+1 := hA.trans (le_add_of_nonneg_right zero_le_one)
  filter_upwards [Y.level_large J,Y.point_small ha he hη] with n hn hp
  let f := fun j : ℤ => j*2^(Y.level n-J)
  let F := I.image f
  refine ⟨F,?_,?_⟩
  · intro i hi
    obtain ⟨q,hq,hg⟩ := mesh_site hn (Y.upper n) hA i hi
    have hmem : q ∈ I := by
      rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
      exact abs_le.mp hq
    obtain ⟨hu,hw⟩ := mesh_size hρ hn hJ' (Y.lower n)
    refine ⟨f q,Finset.mem_image_of_mem f hmem,?_,hg.trans hu⟩
    have h₁ := abs_sub_le (f q:ℝ) (i:ℝ) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at h₁
    exact h₁.trans ((add_le_add (hg.trans hw) hi).trans_eq (by ring))
  intro t ht
  let E := fun j : ℤ => {z | |(j:ℝ)| ≤ (A+1)*Y.W n ∧ ε*Y.B n < |Y.dev n (after (Y.X n) t z) j|}
  have h₁ (j : ℤ) : ((Y.ν n).prod (Y.X n).law).real (E j) ≤ η := by
    by_cases hj : |(j:ℝ)| ≤ (A+1)*Y.W n
    · have hm : MeasurableSet {P | ε*Y.B n < |Y.dev n P j|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (Y.dev_measurable n j))
      refine le_trans ?_ ((((Y.G n).inv.2 t ht).1.measureReal_eq hm).trans_le (hp j hj))
      exact measureReal_mono fun _ hu => hu.2
    simp only [E,hj,false_and,ofPred_false,measureReal_empty,hη.le]
  refine le_trans ?_ ((measureReal_biUnion_finset_le F E).trans
    ((Finset.sum_le_sum fun j _ => h₁ j).trans ?_))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro _ ⟨j,hj,hj'⟩
    exact mem_iUnion₂.mpr ⟨j,hj,hj'⟩
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcard : (F.card:ℝ) ≤ I.card := by exact_mod_cast (Finset.card_image_le (f := f) (s := I))
  exact (mul_le_mul_of_nonneg_right (hcard.trans (le_add_of_nonneg_right zero_le_one))
    hη.le).trans_eq (mul_div_cancel₀ _ (by positivity))

lemma affine_bound {x y : ℝ} (n : ℕ) (hx : |x| ≤ A) (hy : |y| ≤ δ*Y.W n) :
    x*y*Y.H n ≤ A*δ*Y.B n := by
  have hA := (abs_nonneg _).trans hx
  have hH := (Y.G n).H_pos (Y.one n)
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hH,← Y.WH n,← mul_assoc (A*δ),mul_assoc A δ]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hx hy (abs_nonneg _) hA) hH.le

lemma steer_high (n : ℕ) {i j : ℤ} {ω : (Y.Ω n)} {P : Profile ℝ} {η M r : ℝ}
    (hω : good ((Y.X n).N ω)) (hd : Cell.exactDepth ((Y.X n).N ω)) (hP : P 0 = 0)
    (hi : ε*Y.B n < Y.dev n P i) (hij : |(i:ℝ)-j| ≤ δ*Y.W n)
    (hj : |(j:ℝ)| ≤ (A+1)*Y.W n)
    (hs : ω ∈ (Y.X n).success 0 t 0 (δ*Y.B n) i j)
    (hM : |Y.S n P| ≤ M) (he : |Y.S n (after (Y.X n) t (P,ω))-Y.S n P| ≤ η)
    (hu : |Y.dev n (after (Y.X n) t (P,ω)) j| ≤ r*Y.B n)
    (hc : |(Y.X n).current t 0 (P,ω)| ≤ r*Y.B n)
    (hε : 2*r+(1+M)*δ+η*(A+1) ≤ ε) : False := by
  obtain ⟨q,hq,hq'⟩ := hs
  have h₁ := Y.affine_bound n hM ((abs_sub_comm (j:ℝ) i).le.trans hij)
  have h₂ := Y.affine_bound n he hj
  have hw := (evolve_output (Y.G n).line hω hd t P j).1 i q hq
  replace hu := (abs_le.mp hu).2
  replace hc := (abs_le.mp hc).2
  have hscale := mul_le_mul_of_nonneg_right hε ((Y.G n).B_pos (Y.one n)).le
  simp only [dev,affine,after,repin,current,hP] at hi hu hc h₂
  linarith only [hi,h₁,h₂,hw,hu,hc,hq',hscale]

lemma high_cost {ρ η M r : ℝ} (n : ℕ) (F : Finset ℤ)
    (hF : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n → ∃ j ∈ F, |(j:ℝ)| ≤ (A+1)*Y.W n ∧
      |(i:ℝ)-j| ≤ ρ*Y.W n)
    (hr : ρ ≤ δ)
    (hε : 2*r+(1+M)*δ+η*(A+1) ≤ ε)
    (hs : ∀ x y : ℤ, |(x:ℝ)-y| ≤ ρ*Y.W n →
      3/4 ≤ (Y.X n).law.real ((Y.X n).success 0 t 0 (δ*Y.B n) x y)) :
    3/4*(Y.ν n).real (Y.high n A ε) ≤
      (Y.ν n).real {P | M < |Y.S n P|} + (((Y.ν n).prod (Y.X n).law).real
        {z | r*Y.B n < |(Y.X n).current t 0 z|} + (((Y.ν n).prod (Y.X n).law).real
          {z | η < |Y.S n (after (Y.X n) t z)-Y.S n z.1|} + ((Y.ν n).prod (Y.X n).law).real
            {z | ∃ j ∈ F, |(j:ℝ)| ≤ (A+1)*Y.W n ∧ r*Y.B n < |Y.dev n (after (Y.X n) t z) j|})) := by
  have hm : MeasurableSet {P | M < |Y.S n P|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (Y.S_measurable n))
  have hp : ((Y.ν n).prod (Y.X n).law).real {z | M < |Y.S n z.1|} = (Y.ν n).real {P | M < |Y.S n P|} := by
    exact congrArg ENNReal.toReal ((measurePreserving_fst (μ := (Y.ν n)) (ν := (Y.X n).law)).measure_preimage
      hm.nullMeasurableSet)
  rw [← hp]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))))
  refine fiber_lower (by norm_num) (Y.high_measurable n A ε).nullMeasurableSet ?_
  filter_upwards [(Y.G n).limit.2.1] with P hP h
  obtain ⟨i,hi,hi'⟩ := h
  obtain ⟨j,hj,hj',hij⟩ := hF i hi
  refine (hs i j hij).trans ?_
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [(Y.G n).kernel.1] with ω hω hs'
  by_contra hbad
  obtain ⟨h₁,h₂⟩ := not_or.mp hbad
  obtain ⟨h₃,h₄⟩ := not_or.mp h₂
  obtain ⟨h₅,h₆⟩ := not_or.mp h₄
  exact Y.steer_high n hω.1 hω.2 hP hi' (hij.trans (mul_le_mul_of_nonneg_right hr
    ((Y.G n).W_pos (Y.one n)).le)) hj' hs' (not_lt.mp h₁) (not_lt.mp h₅)
    (le_of_not_gt fun hx => h₆ ⟨j,hj,hj',hx⟩) (not_lt.mp h₃) hε

lemma slope_tight (hd : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, (Y.ν n).real {P | M < |Y.S n P|} ≤ δ := by
  have hD := Y.num.hD
  refine ⟨3*Y.num.D/δ,by positivity,?_⟩
  intro n
  refine gap_markov (gap_slope_integrable (Y.G n).inv _ _) (by positivity) ?_
  rw [div_mul_cancel₀ _ hd.ne']
  exact Y.mean_slope n

lemma time_test (hB : 0 < Y.B n) (he : 0 < ε) (hk : 1 ≤ (k:ℝ))
    (hs : 2*M+2*u ≤ ε*((k:ℝ)/2)) (hi : (k:ℝ)/2 * Y.B n ≤ (i:ℝ)*Y.H n)
    (hz : z.1 0 = 0)
    (hc : |(Y.X n).current t i z| ≤ M*Y.B n) (hc' : |(Y.X n).current t 0 z| ≤ M*Y.B n)
    (hp : |Y.dev n (repin ((Y.X n).evolve t z.1 z.2)) i| ≤ u*Y.B n)
    (hq : |Y.dev n z.1 i| ≤ u*Y.B n) :
    |Y.S n (repin ((Y.X n).evolve t z.1 z.2)) - Y.S n z.1| ≤ ε := by
  let P := repin ((Y.X n).evolve t z.1 z.2)
  have ha : 0 < (i:ℝ)*Y.H n :=
    (mul_pos (half_pos (zero_lt_one.trans_le hk)) hB).trans_le hi
  have hid : (Y.S n P - Y.S n z.1)*((i:ℝ)*Y.H n) =
      ((Y.X n).current t i z - (Y.X n).current t 0 z) - (Y.dev n P i - Y.dev n z.1 i) := by
    unfold dev affine current
    rw [hz]
    change _ = _ - ((Y.X n).evolve t z.1 z.2 i - (Y.X n).evolve t z.1 z.2 0 -
      Y.S n P * i * Y.H n - _)
    ring
  have hh : |(Y.S n P - Y.S n z.1)*((i:ℝ)*Y.H n)| ≤ ε*((i:ℝ)*Y.H n) := by
    rw [hid]
    refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hc hc'))
      ((abs_sub _ _).trans (add_le_add hp hq))).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi he.le)
    linarith only [mul_le_mul_of_nonneg_right hs hB.le]
  rw [abs_mul,abs_of_pos ha] at hh
  exact le_of_mul_le_mul_right hh ha

lemma slope_time {A ε : ℝ}
    (hA : 1 ≤ A) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) (A*Y.time n),
      ((Y.ν n).prod (Y.X n).law).real
        {z | ε < |Y.S n (repin ((Y.X n).evolve t z.1 z.2)) - Y.S n z.1|} ≤ ε := by
  let u := ε/4
  have hu : 0 < u := by unfold u; positivity
  let M := Y.num.D*(1+Y.num.L*A)/u
  obtain ⟨k,hk,hs⟩ := time_scale he M u
  filter_upwards [Y.point_law hk hu] with n hp
  intro t ht
  obtain ⟨i,hi,hi'⟩ := Y.time_site hk n
  have hc := (Y.G n).current_prob (Y.one n) hA ht i hu
  have hc' := (Y.G n).current_prob (Y.one n) hA ht 0 hu
  have hd := hp i hi _ ((Y.G n).inv.2 t ht.1).1
  have hd' := hp i hi Prod.fst measurePreserving_fst.hasLaw
  have h₁ := (measureReal_union_le _ _).trans (add_le_add hc hc')
  have h₂ := (measureReal_union_le _ _).trans (add_le_add hd hd')
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq
    (show u+u+(u+u) = ε by unfold u; ring)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hz : ∀ᵐ z ∂(Y.ν n).prod (Y.X n).law, z.1 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Y.G n).limit.2.1
  filter_upwards [hz] with z hz' h
  by_contra hbad
  simp only [mem_union,mem_ofPred_eq,not_or,not_le,not_lt] at hbad
  exact not_lt_of_ge (Y.time_test ((Y.G n).B_pos (Y.one n)) he hk hs hi' hz'
    hbad.1.1.le hbad.1.2.le hbad.2.1 hbad.2.2) h

lemma uniform_upper (hA : 1 ≤ A) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, (Y.ν n).real (Y.high n A ε) ≤ δ := by
  let r := ε/4
  let p := δ/8
  have hr : 0 < r := by unfold r; positivity
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨M,hM,hM'⟩ := Y.slope_tight hp
  let d := min (r*p) (r/(1+M))
  let η := min p (r/(A+1))
  have hA' := zero_lt_one.trans_le hA
  have hη : 0 < η := by unfold η; positivity
  have hd' : 0 < d := by unfold d; positivity
  have h₁ : (1+M)*d ≤ r := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  have h₂ : η*(A+1) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₃ : 2*r+(1+M)*d+η*(A+1) ≤ ε := by
    unfold r at *
    linarith only [h₁,h₂]
  obtain ⟨ρ,hρ,hρ',T,ht⟩ := GapNumbers.small_steer.{v} Y.num hd'
  filter_upwards [Y.grow.eventually (eventually_ge_atTop T),Y.slope_time (A := 1) le_rfl hη,
    Y.window_net hρ.1 hA hr hp] with n hn he' hw
  obtain ⟨τ,hτ,hs,hc⟩ := ht (Y.holds n) (Y.time n) hn
  obtain ⟨F,hF,hnet⟩ := hw
  have h₄ := Y.high_cost n F hF hρ' h₃ hs
  have hi := (((Y.G n).inv.2 τ hτ.1).2 0).1
  have hB : 0 < Y.B n := (Y.G n).B_pos (Y.one n)
  have hcur : ((Y.ν n).prod (Y.X n).law).real {z | r*Y.B n < |(Y.X n).current τ 0 z|} ≤ p := by
    refine gap_markov hi (by positivity) (hc.trans ?_)
    exact (mul_le_mul_of_nonneg_right (show d ≤ r*p from min_le_left _ _) hB.le).trans_eq
      (by ring)
  rw [one_mul] at he'
  have hslope := (he' τ hτ).trans (show η ≤ p from min_le_left _ _)
  have he₅ := h₄.trans (add_le_add (hM' n)
    (add_le_add hcur (add_le_add hslope (hnet τ hτ.1))))
  unfold p at he₅
  linarith only [he₅,hd]

lemma path_test (n : ℕ) {P : Profile ℝ} {ω : (Y.Ω n)} {x y : ℤ} {q : ℝ}
    (hn : good ((Y.X n).N ω)) (hd : Cell.exactDepth ((Y.X n).N ω))
    (hP : P 0 = 0) (hp : (Y.X n).HasScore 0 (Y.time n) 0 x y ω q)
    (hy : |(y:ℝ)| ≤ A*Y.W n)
    (hi : |Y.dev n P x| ≤ ε*Y.B n)
    (ho : Y.out n (P,ω) ∉ Y.high n A ε)
    (hs : |Y.S n (Y.out n (P,ω)) - Y.S n P| ≤ δ) (hA : δ*A ≤ ε) :
    q-Y.time n*(Y.X n).speed 0+Y.S n P*((x:ℝ)-y)*Y.H n ≤
      Y.gain n (P,ω)+3*ε*Y.B n := by
  have h₁ := (evolve_output (Y.G n).line hn hd _ P _).1 _ _ hp
  have h₂ : Y.dev n (Y.out n (P,ω)) y ≤ ε*Y.B n :=
    le_of_not_gt fun h => ho ⟨y,hy,h⟩
  have he := (Y.affine_bound n hs hy).trans
    (mul_le_mul_of_nonneg_right hA ((Y.G n).B_pos (Y.one n)).le)
  have h₃ := (abs_le.mp hi).1
  simp only [dev,affine,gain,current,out,repin,hP] at h₂ he h₃ ⊢
  linarith only [h₁,h₂,he,h₃]

def testBad (n : ℕ) (A ε δ : ℝ) : Set (Profile ℝ × (Y.Ω n)) :=
  {z | Y.out n z ∈ Y.high n A ε} ∪ {z | δ < |Y.S n (Y.out n z) - Y.S n z.1|}

lemma out_measurable (n : ℕ) : Measurable (Y.out n) :=
  Measurable.of_eval fun i => ((Y.X n).evolve_joint (Y.time n) i).sub ((Y.X n).evolve_joint (Y.time n) 0)

lemma testBad_measurable (n : ℕ) (A ε δ : ℝ) : MeasurableSet (Y.testBad n A ε δ) :=
  ((Y.high_measurable n A ε).preimage (Y.out_measurable n)).union
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (((Y.S_measurable n).comp (Y.out_measurable n)).sub ((Y.S_measurable n).comp measurable_fst))))

lemma test_prob {η : ℝ} (hA : 1 ≤ A) (he : 0 < ε) (hd : 0 < δ)
    (hη : 0 < η) (hle : δ ≤ η) :
    ∀ᶠ n in atTop, ((Y.ν n).prod (Y.X n).law).real (Y.testBad n A ε δ) ≤ 2*η := by
  filter_upwards [Y.uniform_upper hA he hη,Y.slope_time le_rfl hd] with n hn hs
  have ht := zero_le_one.trans (Y.one n)
  have hm := (((Y.G n).inv.2 _ ht).1).measureReal_eq (Y.high_measurable n A ε)
  rw [two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add (hm.trans_le hn)
    ((hs _ ⟨ht,(one_mul _).ge⟩).trans hle))

def richEvent (n : ℕ) (A ε : ℝ) (pos : Bool) : Set (Y.Ω n) :=
  {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ A*Y.W n ∧ |(y:ℝ)| ≤ A*Y.W n ∧
    (if pos then y ≤ x else x ≤ y) ∧ ∃ q, (Y.X n).HasScore 0 (Y.time n) 0 x y ω q ∧
      Y.time n*(Y.X n).speed 0-ε*Y.B n ≤ q}

def lowTest (n : ℕ) (A ε : ℝ) : Set (Profile ℝ × (Y.Ω n)) :=
  {z | Y.gain n z < -(4*ε*Y.B n)} \ Y.testBad n A ε (ε/A)

lemma gain_measurable (n : ℕ) : Measurable (Y.gain n) :=
  (((Y.X n).evolve_joint _ 0).sub ((measurable_pi_apply 0).comp measurable_fst)).sub_const _

lemma lowTest_measurable (n : ℕ) (A ε : ℝ) : MeasurableSet (Y.lowTest n A ε) :=
  (measurableSet_lt (Y.gain_measurable n) measurable_const).diff (Y.testBad_measurable _ _ _ _)

lemma low_fiber {ω : (Y.Ω n)} (hn : good ((Y.X n).N ω)) (hd : Cell.exactDepth ((Y.X n).N ω))
    (hA : 1 ≤ A) (hp : ∀ i : ℤ, |(i:ℝ)| ≤ A*Y.W n →
      (Y.ν n).real {P | ε*Y.B n < |Y.dev n P i|} ≤ ε)
    (he : ω ∈ Y.richEvent n A ε true ∩ Y.richEvent n A ε false) :
    (Y.ν n).real {P | (P,ω) ∈ Y.lowTest n A ε} ≤ 2*ε := by
  obtain ⟨⟨x,y,hx,hy,hxy,q,hq,hq'⟩,⟨u,v,hu,hv,huv,r,hr,hr'⟩⟩ := he
  rw [two_mul]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add (hp x hx) (hp u hu)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [(Y.G n).limit.2.1] with P hP h
  obtain ⟨hl,hb⟩ := h
  have ho : Y.out n (P,ω) ∉ Y.high n A ε := fun h => hb (Or.inl h)
  have hs : |Y.S n (Y.out n (P,ω)) - Y.S n P| ≤ ε/A :=
    le_of_not_gt fun h => hb (Or.inr h)
  have heA := (div_mul_cancel₀ ε (zero_lt_one.trans_le hA).ne').le
  change Y.gain n (P,ω) < -(4*ε*Y.B n) at hl
  rcases le_total 0 (Y.S n P) with hS | hS
  · left
    change ε*Y.B n < |Y.dev n P x|
    refine lt_of_not_ge fun hi => ?_
    have htest := Y.path_test n hn hd hP hq hy hi ho hs heA
    have hz := mul_nonneg (mul_nonneg hS (sub_nonneg.mpr
      (Int.cast_le.mpr (show y ≤ x from hxy) : (y:ℝ) ≤ x))) ((Y.G n).H_pos (Y.one n)).le
    linarith only [htest,hz,hq',hl]
  · right
    change ε*Y.B n < |Y.dev n P u|
    refine lt_of_not_ge fun hi => ?_
    have htest := Y.path_test n hn hd hP hr hv hi ho hs heA
    have hz := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hS (sub_nonpos.mpr
      (Int.cast_le.mpr (show u ≤ v from huv) : (u:ℝ) ≤ v))) ((Y.G n).H_pos (Y.one n)).le
    linarith only [htest,hz,hr',hl]

lemma gain_lower (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ((Y.ν n).prod (Y.X n).law).real {z | Y.gain n z < -(ε*Y.B n)} ≤ δ := by
  let η := min (min (ε/4) (δ/8)) (1/4)
  have hη : 0 < η := by unfold η; positivity
  have hη₀ : η ≤ 1/4 := min_le_right _ _
  have hη₁ : η ≤ ε/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ δ/8 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨A,hA,hr⟩ := GapNumbers.rich_at.{v} Y.num hη
  have ha := zero_lt_one.trans_le hA
  filter_upwards [Y.point_small hA hη hη,Y.test_prob hA hη (div_pos hη ha)
    hη (div_le_self hη.le hA)] with n hp ht
  have hu : (Y.X n).law.real (Y.richEvent n A η true ∩ Y.richEvent n A η false)ᶜ ≤ 2*η := by
    rw [compl_inter,two_mul]
    exact (measureReal_union_le _ _).trans
      (add_le_add (hr (Y.holds n) _ (Y.one n) 0 le_rfl true)
        (hr (Y.holds n) _ (Y.one n) 0 le_rfl false))
  have hv : ((Y.ν n).prod (Y.X n).law).real (Y.lowTest n A η) ≤ 2*η + 2*η := by
    refine fiber_upper (by linarith only [hη₀]) (by positivity) hu
      (Y.lowTest_measurable _ _ _).nullMeasurableSet ?_
    filter_upwards [(Y.G n).kernel.1] with ω hω
    exact Y.low_fiber hω.1 hω.2 hA hp
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hv ht).trans (by linarith only [hη₂,hη])))
  intro z hz
  by_cases hb : z ∈ Y.testBad n A η (η/A)
  · exact Or.inr hb
  exact Or.inl ⟨lt_of_lt_of_le hz (neg_le_neg (mul_le_mul_of_nonneg_right
    (show 4*η ≤ ε by linarith only [hη₁]) ((Y.G n).B_pos (Y.one n)).le)),hb⟩

end TetrominoDeposition.Mix.GapFamily
