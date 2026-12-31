/-
Le Chen. The increment of the excess function is at most the time integral of the expected
gain of the extra entry on the line. Book, Chapter 15 (the upper bound in E:fixed-hole).
-/
module

public import TetrominoDeposition.Cell.IncrementLimit
public import TetrominoDeposition.Cell.Plant

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory ProbabilityTheory

open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {s t : Time}

/-! ### The ordinary steps carry the gain while the vacancy is inside -/

lemma race_same (d : ℤ) (L : ℕ) (p : Race) (w : List Launch) :
    (w.foldl (boxSend d L) p).original = (w.foldl send p).original ∧
      (w.foldl (boxSend d L) p).cut = (w.foldl send p).cut := by
  suffices ∀ p p' : Race, p.original = p'.original → p.cut = p'.cut →
      (w.foldl (boxSend d L) p).original = (w.foldl send p').original ∧
        (w.foldl (boxSend d L) p).cut = (w.foldl send p').cut from this p p rfl rfl
  induction w with
  | nil => exact fun _ _ h1 h2 => ⟨h1, h2⟩
  | cons z w ih =>
    intro p p' h1 h2
    refine ih _ _ ?_ ?_ <;> rcases z with ⟨_ | i, e⟩ <;> simp [boxSend, send, h1, h2]

/-- The ordinary steps at the E launches, in extended reals. -/
def ordinarySum (d : ℤ) (L : ℕ) (y : ℤ) (b : ℝ) (t : Time) (n : Counts) (B : Bits) : ℝ≥0∞ :=
  ∑ i ∈ Finset.Ico d (d+L-1), ∑ k ∈ Finset.range (fieldOf n B (i,true) t),
    ENNReal.ofReal (launchTerm d L y b n B t (point (fieldOf n B) (i,true) t k) i true)

variable (d : ℤ) (L : ℕ) [NeZero L]

lemma gain_ordinary (hn : regular n) (B : Bits) (t : Time) (y : ℤ) (hy : 1 ≤ y) (b : ℝ)
    (hin : inside d L (runPair y 0 b) (supplied d L n B t)) :
    ENNReal.ofReal (gain y 0 b d L (supplied d L n B t)) = ordinarySum d L y b t n B := by
  have h0 : ∀ i e u, 0 ≤ launchTerm d L y b n B t u i e := fun _ _ _ => holeTerm_nonneg _ _ _ _ _
  have hf : ∀ i u, launchTerm d L y b n B t u i false = 0 := fun _ _ =>
    holeTerm_off _ _ _ _ _ (by simp)
  have hx : ∑ m ∈ Finset.range (boxSched d L n 0 t).length,
      (if (boxSched d L n 0 t)[m]!.1 < d+L-1 then (0:ℝ) else
        inserted d L (runPair y 0 b) (supplied d L n B t) flat m -
          inserted d L (runPair y 0 b) (supplied d L n B t) flat (m+1)) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm := Finset.mem_range.mp hm
    split_ifs with hi
    · rfl
    rw [getElem!_pos _ m hm] at hi
    have hw := supplied_boxWord d L hn B t
    have hl : m < (supplied d L n B t).length := by rw [hw]; simpa [boxWord, letters] using hm
    have hz : (supplied d L n B t)[m].1 = none := by
      simp only [hw, boxWord, letters, List.getElem_map, dec, hi, ite_false]
    have hc := hin ((supplied d L n B t).take m) _ _
      (by rw [← List.drop_eq_getElem_cons hl, List.take_append_drop])
    simp only [← (race_same d L _ _).2] at hc
    exact (step_none d L y b _ m hl hz).2 hc.1 hc.2
  rw [gain_launches d L hn B t y hy b, hx, add_zero, ordinarySum,
    ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun e _ =>
      Finset.sum_nonneg fun k _ => h0 _ _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [hf, Finset.sum_const_zero, add_zero]
  exact ENNReal.ofReal_sum_of_nonneg fun k _ => h0 _ _ _

/-! ### The integral over the launch time -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

omit [NeZero L] in
lemma launches_meas {F : ClockField × Time → ℝ≥0∞} (hF : Measurable F) (p : Tag) (t : Time) :
    Measurable fun x : ClockField => ∑ k ∈ Finset.range (x p t), F (x, point x p t k) := by
  have hc : Measurable fun x : ClockField => x p t :=
    (measurable_pi_apply t).comp (measurable_pi_apply p)
  have h : (fun x : ClockField => ∑ k ∈ Finset.range (x p t), F (x, point x p t k)) =
      fun x => ∑' k : ℕ, {x : ClockField | k < x p t}.indicator (fun x => F (x, point x p t k)) x := by
    funext x
    rw [tsum_eq_sum (s := Finset.range (x p t))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp only [indicator, mem_ofPred_eq, Finset.mem_range.mp hk, ite_true]
    · intro k hk
      have hk' : ¬ k < x p t := fun hx => hk (Finset.mem_range.mpr hx)
      simp only [indicator, mem_ofPred_eq, hk', ite_false]
  rw [h]
  exact Measurable.tsum fun k => (hF.comp (measurable_id.prodMk (point_meas p t k))).indicator
    (measurableSet_lt measurable_const hc)

/-- The expected test at a launch inserted at time s, summed over the box. -/
def insertedSum (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (d : ℤ) (L : ℕ) (y : ℤ) (b : ℝ)
    (t : Time) (s : ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.Ico d (d+L-1), ∫⁻ ω, launchTest d L y b t i true
    (insertAt (i,true) s.toNNReal (fieldOf (N ω) (M ω)), s.toNNReal) ∂P

omit [NeZero L] in
lemma inserted_meas (h : MarkedClocks α P N M) (y : ℤ) (b : ℝ) (t : Time) (i : ℤ) :
    Measurable fun s : ℝ => ∫⁻ ω, launchTest d L y b t i true
      (insertAt (i,true) s.toNNReal (fieldOf (N ω) (M ω)), s.toNNReal) ∂P :=
  Measurable.lintegral_prod_right'
    ((launchTest_meas d L y b t i true).comp (plant_meas (freshRegions α Ω P N M h).1 (i,true)))

omit [NeZero L] in
lemma ordinary_integral (h : MarkedClocks α P N M) (y : ℤ) (b : ℝ) (t : Time) :
    ∫⁻ ω, ordinarySum d L y b t (N ω) (M ω) ∂P =
      (intensity α true : ℝ≥0∞) * ∫⁻ s in Ioc (0:ℝ) (t:ℝ), insertedSum P N M d L y b t s := by
  have mX := (freshRegions α Ω P N M h).1
  unfold ordinarySum insertedSum
  rw [lintegral_finsetSum _ fun i _ => inserted_meas d L h y b t i, Finset.mul_sum,
    lintegral_finsetSum']
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_Ico.mp hi
    exact launch_insertion d L h y b t true hi.1 hi.2
  · intro i hi
    have hi := Finset.mem_Ico.mp hi
    refine ((launches_meas (launchTest_meas d L y b t i true) (i,true) t).comp mX).aemeasurable.congr
      ?_
    filter_upwards [regular_ae h.1] with ω hn
    exact Finset.sum_congr rfl fun k hk =>
      launchTest_eq d L hn (M ω) y b t true hi.1 hi.2 (Finset.mem_range.mp hk)

omit [NeZero L] in
lemma sum_lintegral_le {ι : Type*} (S : Finset ι) (f : ι → Ω → ℝ≥0∞) :
    ∑ i ∈ S, ∫⁻ ω, f i ω ∂P ≤ ∫⁻ ω, ∑ i ∈ S, f i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- Only the two boundary sites gain (E launches at k and k+1). -/
lemma inserted_le (h : MarkedClocks α P N M) (y a : ℤ) (q : ℕ) (hs : 0 < s) (hst : s ≤ t) :
    insertedSum P N M (-q : ℤ) (2*q+2) y a t s ≤ ∫⁻ ω, boxPair y a q (N ω) (M ω) t s ∂P := by
  unfold insertedSum
  simp only [Real.toNNReal_coe]
  rw [Finset.sum_congr rfl fun i _ => fresh_law (-q : ℤ) (2*q+2) h hs hst y a i true]
  refine (sum_lintegral_le _ _).trans (lintegral_mono fun ω => ?_)
  set k := (boxRace y a q (N ω) (M ω) s t).cut
  let f := fun i => ENNReal.ofReal (holeTerm (score (boxRace y a q (N ω) (M ω) s t).original) k i
    true (boxRest q (N ω) (M ω) s))
  change ∑ i ∈ _, f i ≤ f k + f (k+1)
  rw [← Finset.sum_pair (show k ≠ k+1 by omega)]
  refine Finset.sum_le_sum_of_ne_zero fun i _ hi => ?_
  by_contra hc
  refine hi ?_
  have : ¬ (true = true ∧ (i = k ∨ i = k+1)) := by simpa using hc
  simp only [f, holeTerm_off _ _ _ _ _ this, ENNReal.ofReal_zero]

/-- E:fixed-hole, the upper bound: the increment of the expected hinge is at
most α times the integral over the physical launch time of E(D_k + D_{k+1}). -/
theorem hinge_gain (h : MarkedClocks α P N M) (t : Time) (y : ℤ) (hy : 1 ≤ y) (a : ℤ) :
    ENNReal.ofReal (hinge P N M t (y+1) 0 a - hinge P N M t y 0 a) ≤
      (intensity α true : ℝ≥0∞) * ∫⁻ s in Ioc (0:ℝ) (t:ℝ), ∫⁻ ω,
        lineGain (N ω) (M ω) t s.toNNReal y a ∂P := by
  let G := fun (q : ℕ) ω => boxGain y 0 a t q (N ω) (M ω)
  let E := fun q : ℕ => exitSet (runPair y 0 a) t N M q
  let I := fun (q : ℕ) (s : ℝ) => insertedSum P N M (-q : ℤ) (2*q+2) y a t s
  obtain ⟨hG, hU⟩ := box_gain_avg h t hy 0 (a:ℝ)
  have hE := fun q => exit_meas h (runPair y 0 a) t q
  -- the gain outside the exits
  have hlim : Tendsto (fun q => ENNReal.ofReal (∫ ω in (E q)ᶜ, G q ω ∂P)) atTop
      (𝓝 (ENNReal.ofReal (hinge P N M t (y+1) 0 a - hinge P N M t y 0 a))) := by
    refine ENNReal.tendsto_ofReal ?_
    have := hU.sub (gain_loss h t hy 0 (a:ℝ))
    rw [sub_zero] at this
    refine this.congr fun q => ?_
    rw [← integral_add_compl (hE q) (hG q).1]
    exact add_sub_cancel_left _ _
  have hstep : ∀ q, ENNReal.ofReal (∫ ω in (E q)ᶜ, G q ω ∂P) ≤
      (intensity α true : ℝ≥0∞) * ∫⁻ s in Ioc (0:ℝ) (t:ℝ), I q s := by
    intro q
    rw [ofReal_integral_eq_lintegral_ofReal (hG q).1.integrableOn
      (Eventually.of_forall (hG q).2), ← ordinary_integral]
    · refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral (E q)ᶜ _)
      filter_upwards [ae_restrict_mem (hE q).compl, ae_restrict_of_ae (regular_ae h.1)] with ω hω hn
      exact (gain_ordinary (-q : ℤ) (2*q+2) hn (M ω) t y hy a (not_not.mp hω)).le
    · exact h
  -- reverse Fatou in the launch time
  let C : ℝ≥0∞ := 3 * scoreTail P N M t 0
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (scoreTail_zero h t).1
  have hs : ∀ s ∈ Ioc (0:ℝ) (t:ℝ), 0 < s.toNNReal ∧ s.toNNReal ≤ t ∧ (s.toNNReal : ℝ) = s :=
    fun s hs => ⟨Real.toNNReal_pos.mpr hs.1, Real.toNNReal_le_iff_le_coe.mpr hs.2,
      Real.coe_toNNReal s hs.1.le⟩
  have hI : ∀ q, ∀ s ∈ Ioc (0:ℝ) (t:ℝ),
      I q s ≤ ∫⁻ ω, boxPair y a q (N ω) (M ω) t s.toNNReal ∂P := by
    intro q s h1
    obtain ⟨h2, h3, h4⟩ := hs s h1
    have := inserted_le h y a q h2 h3
    rwa [h4] at this
  have hfat := limsup_lintegral_le (μ := volume.restrict (Ioc (0:ℝ) (t:ℝ))) (f := I) (fun _ => C)
    (fun q => Finset.measurable_sum _ fun i _ => inserted_meas (-q : ℤ) (2*q+2) h y a t i)
    (fun q => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h1
      refine (hI q s h1).trans ?_
      simpa only [add_zero, tsub_zero] using pair_tail h (hs s h1).2.1 y a q 0)
    (by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
  calc _ = limsup (fun q => ENNReal.ofReal (∫ ω in (E q)ᶜ, G q ω ∂P)) atTop := hlim.limsup_eq.symm
    _ ≤ limsup (fun q => (intensity α true : ℝ≥0∞) * ∫⁻ s in Ioc (0:ℝ) (t:ℝ), I q s) atTop :=
        limsup_le_limsup (Eventually.of_forall hstep)
    _ = (intensity α true : ℝ≥0∞) * limsup (fun q => ∫⁻ s in Ioc (0:ℝ) (t:ℝ), I q s) atTop :=
        ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top
    _ ≤ _ := by
        refine mul_le_mul_right (hfat.trans (lintegral_mono_ae ?_)) _
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h1
        exact (limsup_le_limsup (Eventually.of_forall fun q => hI q s h1)).trans
          (pair_limsup h (hs s h1).2.1 y hy a)

open FlatIncrements in
/-- The same for the excess functions of the target. -/
theorem excess_gain (h : MarkedClocks α P N M) (t : Time) (m : ℕ) (hm : 1 ≤ m) (a : ℤ) :
    ENNReal.ofReal (excess P N M t (m+1) a - excess P N M t m a) ≤
      (intensity α true : ℝ≥0∞) * ∫⁻ s in Ioc (0:ℝ) (t:ℝ), ∫⁻ ω,
        lineGain (N ω) (M ω) t s.toNNReal m a ∂P := by
  have := hinge_gain h t (m:ℤ) (by exact_mod_cast hm) a
  rw [show ((m:ℤ)+1) = ((m+1 : ℕ) : ℤ) by push_cast; rfl] at this
  exact this

end Competition

end TetrominoDeposition.Cell
