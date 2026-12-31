/-
Le Chen. A tie goes to the list, so the best totals of the upright bar at a price are the
limits of those at the prices just below it. The tables of units 10 and 13 hold off the ties;
here they pass to every price. Edge-first contact, as in T:sh-order. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Bar.PriceAtTarget
public import TetrominoDeposition.Bar.JumpMean
public import TetrominoDeposition.Bar.Transpose

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceSample (shiftArr)
open Exchange.PriceIdentity (gSup tiePrices tiePrices_ae)

/-! ### Arrays one of which is a little larger -/

section Near

variable {F F' H A J : ℤ → WithBot ℝ} {d b b' : ℝ} {a : ℤ}

/-- `F'` is at least `F` and at most `F` plus `d`. -/
def Near (d : ℝ) (F F' : ℤ → WithBot ℝ) : Prop :=
  ∀ y, F y ≤ F' y ∧ F' y ≤ F y + (d : WithBot ℝ)

lemma Near.launch (h : Near d F F') (σ ρ : ℝ) (a : ℤ) :
    Near d (launchArr σ ρ a F) (launchArr σ ρ a F') := by
  have step (c : ℝ) : F' a + (c : WithBot ℝ) ≤ F a + (c : WithBot ℝ) + (d : WithBot ℝ) := by
    rw [add_right_comm]; exact add_le_add_left (h a).2 _
  intro y
  unfold launchArr
  split_ifs
  · exact ⟨add_le_add_left (h a).1 _, step σ⟩
  · refine ⟨max_le_max (h y).1 (add_le_add_left (h a).1 _), ?_⟩
    rw [← max_add_add_right]
    exact max_le_max (h y).2 (step ρ)
  · exact h y

lemma Near.shift (h : Near d F F') (lab : ℤ → Option Bool) :
    Near d (shiftArr F lab) (shiftArr F' lab) := by
  intro y
  unfold Exchange.PriceSample.shiftArr
  rw [← max_add_add_right]
  constructor
  · refine max_le_max ?_ ?_ <;> split_ifs
    exacts [le_rfl, (h _).1, (h _).1, le_rfl]
  · refine max_le_max ?_ ?_ <;> split_ifs
    exacts [bot_le, (h _).2, (h _).2, bot_le]

lemma Near.total (h : Near d F F') (hF : {y | F y ≠ ⊥}.Finite) (hF' : {y | F' y ≠ ⊥}.Finite)
    (hd : 0 ≤ d) : |WithBot.unbotD 0 (gSup F H) - WithBot.unbotD 0 (gSup F' H)| ≤ d := by
  refine unbot_abs hd ?_ ?_
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    refine ((add_le_add_left (h y).1 _).trans (le_csSup (bdd_total hF') ⟨y, rfl⟩)).trans ?_
    exact le_add_of_nonneg_right (WithBot.coe_le_coe.2 hd)
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    refine (add_le_add_left (h y).2 _).trans ?_
    rw [add_right_comm]
    exact add_le_add_left (le_csSup (bdd_total hF) ⟨y, rfl⟩) _

/-- The better of the two scores at a price. -/
def tieArr (A J : ℤ → WithBot ℝ) (b : ℝ) (y : ℤ) : WithBot ℝ := max (A y) (J y + (b : WithBot ℝ))

lemma near_price (h : b' ≤ b) : Near (b - b') (tieArr A J b') (tieArr A J b) := by
  intro y
  have h0 : (0 : WithBot ℝ) ≤ ((b - b' : ℝ) : WithBot ℝ) := WithBot.coe_le_coe.2 (sub_nonneg.2 h)
  unfold tieArr
  rw [← max_add_add_right, add_assoc, ← WithBot.coe_add, add_sub_cancel]
  exact ⟨max_le_max le_rfl (add_le_add_right (WithBot.coe_le_coe.2 h) _),
    max_le_max (le_add_of_nonneg_right h0) le_rfl⟩

lemma tieArr_bot {y : ℤ} : tieArr A J b y = ⊥ ↔ A y = ⊥ ∧ J y = ⊥ := by
  unfold tieArr
  rw [Exchange.PriceIdentity.wb_max_eq_bot_iff, WithBot.add_eq_bot]
  simp

lemma finite_tieArr (hA : {y | A y ≠ ⊥}.Finite) (hJ : {y | J y ≠ ⊥}.Finite) (b : ℝ) :
    {y | tieArr A J b y ≠ ⊥}.Finite := by
  refine (hA.union hJ).subset fun y hy => ?_
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact hy (tieArr_bot.2 h)

/-! ### The class just below a price -/

lemma tieLab_below (A J : ℤ → WithBot ℝ) (b : ℝ) (y : ℤ) :
    ∀ᶠ b' in 𝓝[<] b, tieLab A J b' y = tieLab A J b y := by
  unfold tieLab
  cases hA : A y with
  | bot =>
    cases hJ : J y with
    | bot => exact .of_forall fun b' => by simp
    | coe j => exact .of_forall fun b' => by simp [← WithBot.coe_add]
  | coe p =>
    cases hJ : J y with
    | bot => exact .of_forall fun b' => by simp
    | coe j =>
      have hne (c : ℝ) : max (p : WithBot ℝ) ((j : WithBot ℝ) + (c : WithBot ℝ)) ≠ ⊥ := by
        rw [← WithBot.coe_add, ← WithBot.coe_max]; exact WithBot.coe_ne_bot
      by_cases h : p < j + b
      · filter_upwards [Ioo_mem_nhdsLT (show p - j < b by linarith)] with b' hb'
        have h' : p < j + b' := by linarith [hb'.1]
        rw [ite_eq_right (hne _), ite_eq_right (hne _), ← WithBot.coe_add, ← WithBot.coe_add,
          ite_eq_left (WithBot.coe_lt_coe.2 h), ite_eq_left (WithBot.coe_lt_coe.2 h')]
      · filter_upwards [self_mem_nhdsWithin] with b' hb'
        have h' : ¬ p < j + b' := by
          have : b' < b := hb'
          linarith [not_lt.1 h]
        rw [ite_eq_right (hne _), ite_eq_right (hne _), ← WithBot.coe_add, ← WithBot.coe_add,
          ite_eq_right (mt WithBot.coe_lt_coe.1 h), ite_eq_right (mt WithBot.coe_lt_coe.1 h')]

lemma tieLab_below_all (hA : {y | A y ≠ ⊥}.Finite) (hJ : {y | J y ≠ ⊥}.Finite) (b : ℝ) :
    ∀ᶠ b' in 𝓝[<] b, tieLab A J b' = tieLab A J b := by
  filter_upwards [((hA.union hJ).eventually_all).2 fun y _ => tieLab_below A J b y] with b' h
  funext y
  by_cases hy : A y = ⊥ ∧ J y = ⊥
  · unfold tieLab
    rw [hy.1, hy.2]
    simp
  · exact h y (by simpa only [mem_union, mem_ofPred_eq, ← not_and_or] using hy)

/-! ### Limits from below -/

lemma lim_below {g : ℝ → ℝ} (h : ∀ᶠ b' in 𝓝[<] b, |g b' - g b| ≤ b - b') :
    Tendsto g (𝓝[<] b) (𝓝 (g b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun b' => b - b') (𝓝[<] b) (𝓝 0) := by
    have : Tendsto (fun b' => b - b') (𝓝 b) (𝓝 (b - b)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) h h0

/-- The total with the shift first, at a price. -/
def tieLast (a : ℤ) (A J H : ℤ → WithBot ℝ) (b : ℝ) : WithBot ℝ :=
  gSup (launchArr stay move a (shiftArr (tieArr A J b) (tieLab A J b))) H

lemma tieLast_below (hA : {y | A y ≠ ⊥}.Finite) (hJ : {y | J y ≠ ⊥}.Finite) (a : ℤ) (b : ℝ) :
    Tendsto (fun b' => WithBot.unbotD 0 (tieLast a A J H b')) (𝓝[<] b)
      (𝓝 (WithBot.unbotD 0 (tieLast a A J H b))) := by
  refine lim_below ?_
  filter_upwards [tieLab_below_all hA hJ b, self_mem_nhdsWithin] with b' h hb'
  have hb : b' ≤ b := le_of_lt hb'
  unfold tieLast
  rw [h]
  exact (((near_price hb).shift _).launch _ _ _).total
    (finite_launch _ _ _ (finite_shift (finite_tieArr hA hJ _)))
    (finite_launch _ _ _ (finite_shift (finite_tieArr hA hJ _))) (sub_nonneg.2 hb)

lemma tieFirst_below (hA : {y | A y ≠ ⊥}.Finite) (hJ : {y | J y ≠ ⊥}.Finite) (a : ℤ) (b : ℝ) :
    Tendsto (fun b' => WithBot.unbotD 0 (tieFirst a A J H b')) (𝓝[<] b)
      (𝓝 (WithBot.unbotD 0 (tieFirst a A J H b))) := by
  have hA' := finite_launch stay move a hA
  have hJ' := finite_launch stay move a hJ
  refine lim_below ?_
  filter_upwards [tieLab_below_all hA' hJ' b, self_mem_nhdsWithin] with b' h hb'
  have hb : b' ≤ b := le_of_lt hb'
  unfold tieFirst
  dsimp only
  rw [h]
  exact ((near_price hb).shift _).total (finite_shift (finite_tieArr hA' hJ' _))
    (finite_shift (finite_tieArr hA' hJ' _)) (sub_nonneg.2 hb)

end Near

/-- Below each price there are prices of a full set that tend to it. -/
lemma exists_below {p : ℝ → Prop} (h : ∀ᵐ b : ℝ, p b) (b : ℝ) :
    ∃ c : ℕ → ℝ, (∀ k, p (c k)) ∧ Tendsto c atTop (𝓝[<] b) := by
  have hd : Dense {x | p x} := Measure.dense_of_ae h
  have hk (k : ℕ) : ∃ x, p x ∧ x ∈ Ioo (b - 1 / ((k : ℝ) + 1)) b := by
    obtain ⟨x, h1, h2⟩ := hd.exists_between
      (sub_lt_self b (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨x, h1, h2⟩
  choose c hc hI using hk
  refine ⟨c, hc, tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k => (hI k).2⟩⟩
  have h0 : Tendsto (fun k : ℕ => b - 1 / ((k : ℝ) + 1)) atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
    (fun k => (hI k).1.le) fun k => (hI k).2.le

section Cut

variable {n : Counts} {r hor : Time} {l : Ordered.Offers} {bp : ℝ} {a z : ℤ}

lemma finite_dA (hn : good n) : {y | dA n edgeMarks r hor l y ≠ ⊥}.Finite :=
  (finite_fArr hn (bp := 0)).subset fun _ hy h => hy (tieArr_bot.1 h).1

lemma finite_dJ (hn : good n) : {y | dJ n edgeMarks r hor l y ≠ ⊥}.Finite :=
  (finite_fArr hn (bp := 0)).subset fun _ hy h => hy (tieArr_bot.1 h).2

/-- Off the ties the launch may act on the joint scores. -/
lemma tieFirst_eq (hbp : bp ∉ tiePrices l) (H : ℤ → WithBot ℝ) :
    tieFirst a (dA n edgeMarks r hor l) (dJ n edgeMarks r hor l) H bp =
      firstBot a (fArr n edgeMarks r hor l bp) H (labAt n edgeMarks r hor l bp) := by
  have hB : (fun y => launchArr stay move a (dJ n edgeMarks r hor l) y + (bp : WithBot ℝ)) =
      launchArr stay move a fun y => dJ n edgeMarks r hor l y + (bp : WithBot ℝ) :=
    (launchArr_add _).symm
  have h1 : (fun y => max (launchArr stay move a (dA n edgeMarks r hor l) y)
      ((fun y => launchArr stay move a (dJ n edgeMarks r hor l) y + (bp : WithBot ℝ)) y)) =
      launchArr stay move a (fArr n edgeMarks r hor l bp) := by
    rw [hB]; exact launchArr_max.symm
  have h2 : labOf (launchArr stay move a (dA n edgeMarks r hor l))
      (fun y => launchArr stay move a (dJ n edgeMarks r hor l) y + (bp : WithBot ℝ)) =
      launchLab move a (fArr n edgeMarks r hor l bp) (labAt n edgeMarks r hor l bp) := by
    rw [hB]
    funext y
    refine labOf_launch y fun h => no_tie hbp 3 a y ?_
    rw [← h]
    norm_num [move]
  change gSup (shiftArr _ (labOf _ _)) H = gSup (shiftArr _ _) H
  rw [h2]
  exact congrArg (fun F => gSup (shiftArr F _) H) h1

/-- Off the ties the gain is the integrand of the price. -/
lemma tieGain_eq (hbp : bp ∉ tiePrices l) (t : ℝ) (z : ℤ) : tieGain n r hor l bp z =
    if bp ∈ priceSet move n edgeMarks r hor l (t, z) then
      priceInt stay move n edgeMarks r hor l (t, z) bp else 0 := by
  unfold tieGain
  dsimp only
  simp only [← priceSet_iff hbp t z]
  by_cases h : bp ∈ priceSet move n edgeMarks r hor l (t, z)
  · rw [ite_eq_left h, ite_eq_left h, tieFirst_eq hbp, tieFirst_eq hbp]
    have hne : uVal n edgeMarks r hor l (0, z) bp + move ≠ wVal n edgeMarks r hor l (0, z) bp :=
      h.2.2.1
    have hc : (if wVal n edgeMarks r hor l (0, z) bp ≤ uVal n edgeMarks r hor l (0, z) bp + move
        then z + 1 else z) = czVal move n edgeMarks r hor l (0, z) bp := by
      unfold czVal
      exact if_congr (hne.symm.le_iff_lt) rfl rfl
    rw [hc]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

/-- The gain is zero where the list has no score. -/
lemma tieGain_off (h : dA n edgeMarks r hor l z = ⊥) : tieGain n r hor l bp z = 0 := by
  unfold tieGain
  exact ite_eq_right fun h' => (lab_true h'.1).1 h

/-- The gain at a price is the limit of the gains just below it. -/
lemma tieGain_below (hn : good n) (z : ℤ) : Tendsto (fun b' => tieGain n r hor l b' z) (𝓝[<] bp)
    (𝓝 (tieGain n r hor l bp z)) := by
  have hA := finite_dA (r := r) (hor := hor) (l := l) hn
  have hJ := finite_dJ (r := r) (hor := hor) (l := l) hn
  have hlab : ∀ᶠ b' in 𝓝[<] bp, labAt n edgeMarks r hor l b' = labAt n edgeMarks r hor l bp :=
    tieLab_below_all hA hJ bp
  by_cases h : labAt n edgeMarks r hor l bp z = some true ∧
      labAt n edgeMarks r hor l bp (z + 1) = some false
  swap
  · have h0 : tieGain n r hor l bp z = 0 := ite_eq_right h
    rw [h0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlab] with b' hb'
    exact (ite_eq_right (by rwa [hb'])).symm
  obtain ⟨p, hp⟩ := WithBot.ne_bot_iff_exists.1 (lab_true h.1).1
  obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.1
    fun h' : dJ n edgeMarks r hor l (z + 1) = ⊥ => by
      have h1 := lab_false.1 h.2
      rw [h', WithBot.bot_add] at h1
      exact not_lt_bot h1
  have hu {b' : ℝ} (hb : labAt n edgeMarks r hor l b' z = some true) :
      uVal n edgeMarks r hor l (0, z) b' = p := by
    unfold uVal fArr; dsimp only; rw [max_eq_left (lab_true hb).2, ← hp]; rfl
  have hw {b' : ℝ} (hb : labAt n edgeMarks r hor l b' (z + 1) = some false) :
      wVal n edgeMarks r hor l (0, z) b' = q + b' := by
    unfold wVal fArr
    dsimp only
    rw [max_eq_right (lab_false.1 hb).le, ← hq, ← WithBot.coe_add]
    rfl
  let c1 : ℝ := WithBot.unbotD 0 (hMax n edgeMarks r (if q + bp ≤ p + move then z + 1 else z))
  let c2 : ℝ := WithBot.unbotD 0 (hMax n edgeMarks r (if p < q + bp + move then z - 1 else z))
  let G : ℤ → ℝ → ℝ := fun a b' => WithBot.unbotD 0
    (tieFirst a (dA n edgeMarks r hor l) (dJ n edgeMarks r hor l) (hMax n edgeMarks r) b')
  let T : ℝ → ℝ := fun b' => max (min (p + move) (q + b') + c1 - G z b') 0 +
    max (min p (q + b' + move) + c2 - G (z + 1) b') 0
  have hT : Tendsto T (𝓝[<] bp) (𝓝 (T bp)) := by
    have hid : Tendsto (fun b' : ℝ => b') (𝓝[<] bp) (𝓝 bp) := nhdsWithin_le_nhds
    have h1 : Tendsto (G z) (𝓝[<] bp) (𝓝 (G z bp)) := tieFirst_below hA hJ z bp
    have h2 : Tendsto (G (z + 1)) (𝓝[<] bp) (𝓝 (G (z + 1) bp)) := tieFirst_below hA hJ (z + 1) bp
    have hq' := hid.const_add q
    exact ((((tendsto_const_nhds.min hq').add_const c1).sub h1).max tendsto_const_nhds).add
      ((((tendsto_const_nhds.min (hq'.add_const move)).add_const c2).sub h2).max
        tendsto_const_nhds)
  have hval (b' : ℝ) (hb : labAt n edgeMarks r hor l b' = labAt n edgeMarks r hor l bp)
      (h1 : q + b' ≤ p + move ↔ q + bp ≤ p + move)
      (h2 : p < q + b' + move ↔ p < q + bp + move) : tieGain n r hor l b' z = T b' := by
    have hz : labAt n edgeMarks r hor l b' z = some true ∧
        labAt n edgeMarks r hor l b' (z + 1) = some false := by rwa [hb]
    unfold tieGain
    dsimp only
    rw [ite_eq_left hz, hu hz.1, hw hz.2]
    simp only [h1, h2]
    rfl
  rw [hval bp rfl .rfl .rfl]
  refine hT.congr' ?_
  have e1 : ∀ᶠ b' in 𝓝[<] bp, (q + b' ≤ p + move ↔ q + bp ≤ p + move) := by
    by_cases h1 : q + bp ≤ p + move
    · filter_upwards [self_mem_nhdsWithin] with b' hb'
      have : b' < bp := hb'
      exact iff_of_true (by linarith) h1
    · filter_upwards [Ioo_mem_nhdsLT (show p + move - q < bp by linarith)] with b' hb'
      exact iff_of_false (by linarith [hb'.1]) h1
  have e2 : ∀ᶠ b' in 𝓝[<] bp, (p < q + b' + move ↔ p < q + bp + move) := by
    by_cases h1 : p < q + bp + move
    · filter_upwards [Ioo_mem_nhdsLT (show p - move - q < bp by linarith)] with b' hb'
      exact iff_of_true (by linarith [hb'.1]) h1
    · filter_upwards [self_mem_nhdsWithin] with b' hb'
      have : b' < bp := hb'
      exact iff_of_false (by linarith) h1
  filter_upwards [hlab, e1, e2] with b' h3 h4 h5
  exact (hval b' h3 h4 h5).symm

end Cut

/-- The boundary sum at every price, from the one off the ties. -/
theorem tieSum_of (hE : PassageExchange) : TieSum := by
  intro n hn r hor hr l hl bp
  have hA := finite_dA (r := r) (hor := hor) (l := l) hn
  have hJ := finite_dJ (r := r) (hor := hor) (l := l) hn
  have hT := hA.union hJ
  have hmem (b : ℝ) (x : ℤ) (hx : fArr n edgeMarks r hor l b x ≠ ⊥) : x ∈ hT.toFinset := by
    rw [hT.mem_toFinset]
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    exact hx (tieArr_bot.2 h)
  let S := hT.toFinset ∪ hT.toFinset.image fun x => x - 1
  have hS (b : ℝ) (x : ℤ) (hx : fArr n edgeMarks r hor l b x ≠ ⊥) : x ∈ S ∧ x - 1 ∈ S :=
    ⟨Finset.mem_union_left _ (hmem b x hx),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hmem b x hx))⟩
  refine ⟨S, fun a ha => ?_, ?_⟩
  · have h1 : fArr n edgeMarks r hor l bp a = ⊥ := not_not.1 fun h => ha (hS bp a h).1
    have h2 : fArr n edgeMarks r hor l bp (a + 1) = ⊥ := not_not.1 fun h => ha (by
      simpa only [add_sub_cancel_right] using (hS bp (a + 1) h).2)
    obtain ⟨h3, h4⟩ := tieArr_bot.1 h1
    have h5 : shiftArr (fArr n edgeMarks r hor l bp) (labAt n edgeMarks r hor l bp) a = ⊥ := by
      unfold Exchange.PriceSample.shiftArr
      rw [h1, h2, ite_self, ite_self, max_self]
    refine ⟨?_, ?_, tieGain_off h3⟩
    · dsimp only; unfold lastBot; rw [launchArr_vacant h5]; rfl
    · dsimp only; unfold tieFirst; dsimp only; rw [launchArr_vacant h3, launchArr_vacant h4]; rfl
  · obtain ⟨c, hc, hlim⟩ := exists_below (tiePrices_ae l) bp
    have hleft : Tendsto (fun k => ∑ a ∈ S,
        (WithBot.unbotD 0 (tieLast a (dA n edgeMarks r hor l) (dJ n edgeMarks r hor l)
            (hMax n edgeMarks r) (c k)) -
          WithBot.unbotD 0 (tieFirst a (dA n edgeMarks r hor l) (dJ n edgeMarks r hor l)
            (hMax n edgeMarks r) (c k)))) atTop
        (𝓝 (∑ a ∈ S,
        (WithBot.unbotD 0 (tieLast a (dA n edgeMarks r hor l) (dJ n edgeMarks r hor l)
            (hMax n edgeMarks r) bp) -
          WithBot.unbotD 0 (tieFirst a (dA n edgeMarks r hor l) (dJ n edgeMarks r hor l)
            (hMax n edgeMarks r) bp)))) :=
      tendsto_finsetSum _ fun a _ => ((tieLast_below hA hJ a bp).comp hlim).sub
        ((tieFirst_below hA hJ a bp).comp hlim)
    have hright : Tendsto (fun k => ∑ z ∈ S, tieGain n r hor l (c k) z) atTop
        (𝓝 (∑ z ∈ S, tieGain n r hor l bp z)) :=
      tendsto_finsetSum _ fun z _ => (tieGain_below hn z).comp hlim
    refine tendsto_nhds_unique (hleft.congr fun k => ?_) hright
    refine Eq.trans ?_ ((sum_gain (H := hMax n edgeMarks r) (lab_none (bp := c k))
      (finite_fArr hn) (fun x => hMax_ne_bot hn x) (lab_ordered hE hn hr hl) shiftLaunchLeft
      shiftLaunchRight totalLeft totalRight S (hS (c k))).2.trans ?_)
    · exact Finset.sum_congr rfl fun a _ => by rw [tieFirst_eq (hc k)]; rfl
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [tieGain_eq (hc k) 0 z]
      simp only [priceSet_iff (hc k) 0 z]
      rfl

/-- Just below a ring the base total is the one with the launch first, for every price. -/
theorem tieBelow : TieBelow := by
  intro n hn u hor a hu hr l
  obtain ⟨J, hJ⟩ := exists_reach hn u hor l
  have hA' := finite_launch stay move a (finite_dA (r := u) (hor := hor) (l := l) hn)
  have hJ' := finite_launch stay move a (finite_dJ (r := u) (hor := hor) (l := l) hn)
  have hT := hA'.union hJ'
  have hK := hT.union (hT.preimage (add_left_injective (1:ℤ)).injOn)
  obtain ⟨s₀, h0, h⟩ := exists_close hn hr (J ∪ hK.toFinset)
  refine ⟨s₀, h0, fun s h1 h2 bp => ?_⟩
  have hc := h s h1 h2
  have harr := hc.arrivals (l := l) hn hr hu
    ⟨fun k z hz => Finset.mem_union_left _ (hJ.1 k z hz),
      fun z hz => Finset.mem_union_left _ (hJ.2 z hz)⟩
  have eA : dA n edgeMarks s hor l = launchArr stay move a (dA n edgeMarks u hor l) :=
    funext fun y => (harr y).1
  have eJ : dJ n edgeMarks s hor l = launchArr stay move a (dJ n edgeMarks u hor l) :=
    funext fun y => (harr y).2
  change gSup (shiftArr (tieArr (dA n edgeMarks s hor l) (dJ n edgeMarks s hor l) bp)
    (tieLab (dA n edgeMarks s hor l) (dJ n edgeMarks s hor l) bp)) (hMax n edgeMarks s) = _
  rw [eA, eJ]
  set Q := shiftArr (tieArr (launchArr stay move a (dA n edgeMarks u hor l))
    (launchArr stay move a (dJ n edgeMarks u hor l)) bp)
    (tieLab (launchArr stay move a (dA n edgeMarks u hor l))
      (launchArr stay move a (dJ n edgeMarks u hor l)) bp) with hQ
  change _ = gSup Q (Bar.hOpen n u)
  refine congrArg sSup (congrArg range (funext fun y => ?_))
  by_cases hy : Q y = ⊥
  · rw [hy, WithBot.bot_add, WithBot.bot_add]
  · have hin (x : ℤ) (hx : tieArr (launchArr stay move a (dA n edgeMarks u hor l))
        (launchArr stay move a (dJ n edgeMarks u hor l)) bp x ≠ ⊥) :
        x ∈ {y | launchArr stay move a (dA n edgeMarks u hor l) y ≠ ⊥} ∪
          {y | launchArr stay move a (dJ n edgeMarks u hor l) y ≠ ⊥} := by
      by_contra h'
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h'
      exact hx (tieArr_bot.2 h')
    have hy' : y ∈ hK.toFinset := hK.mem_toFinset.2
      ((support_shiftArr hy).imp (hin y) (hin (y + 1)))
    rw [hc.hOpen (Finset.mem_union_left _ (Finset.mem_union_right _ hy'))]

end TetrominoDeposition.Bar
