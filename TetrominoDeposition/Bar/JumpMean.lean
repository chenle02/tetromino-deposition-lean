/-
Le Chen. The jumps of the base total of the upright bar at one more launch, summed in absolute
value over the sites, have a finite mean which is uniform in the cut and the price. Edge-first
contact, as in T:sh-order. Book, Chapter 20. The majorant is the one of the one-cell case,
`Exchange.PriceIdentity.JumpMean.maj`: a launch changes an entry by at most four cells.
-/
module

public import TetrominoDeposition.Bar.JumpTarget
public import TetrominoDeposition.Bar.JumpSum
public import TetrominoDeposition.Bar.SampleMeas
public import TetrominoDeposition.Exchange.PriceIdentity.JumpMean
public import TetrominoDeposition.Exchange.PriceIdentity.PassEnv
public import TetrominoDeposition.Mix.PathCount
public import TetrominoDeposition.Speed.AffineTails.StopWinBasic

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceSample (shiftArr)
open Exchange.PriceIdentity (gSup envK)
open Exchange.PriceIdentity.JumpMean (refs maj ex maj_nonneg maj_lintegral)

/-! ### Two arrays that differ near one site -/

section Arrays

variable {F F' P Q H : ℤ → WithBot ℝ} {lab lab' : ℤ → Option Bool} {a : ℤ} {W : ℝ}

/-- `P` is at most `Q`, except near `a`, where it is at most some entry of `Q` plus four. -/
def NearFour (a : ℤ) (P Q : ℤ → WithBot ℝ) : Prop :=
  ∀ y, P y ≤ Q y ∨ (|y - a| ≤ 2 ∧ ∃ y', P y ≤ Q y' + ((4 : ℝ) : WithBot ℝ))

lemma le_add_four (x : WithBot ℝ) : x ≤ x + ((4 : ℝ) : WithBot ℝ) :=
  le_add_of_nonneg_right (WithBot.coe_le_coe.2 (by norm_num : (0 : ℝ) ≤ 4))

lemma total_near (hQ : {y | Q y ≠ ⊥}.Finite) (h0 : ∀ y, 0 ≤ H y) (hW0 : 0 ≤ W)
    (hW : ∀ y, |y - a| ≤ 2 → H y ≤ (W : WithBot ℝ)) (h : NearFour a P Q) :
    gSup P H ≤ gSup Q H + ((4 + W : ℝ) : WithBot ℝ) := by
  have top (y : ℤ) : Q y + H y ≤ gSup Q H := le_csSup (bdd_total hQ) ⟨y, rfl⟩
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  dsimp only
  rcases h y with h1 | ⟨h1, y', h2⟩
  · refine ((add_le_add_left h1 _).trans (top y)).trans (le_add_of_nonneg_right ?_)
    exact WithBot.coe_le_coe.2 (by linarith : (0 : ℝ) ≤ 4 + W)
  · calc P y + H y ≤ (Q y' + ((4 : ℝ) : WithBot ℝ)) + (W : WithBot ℝ) := add_le_add h2 (hW y h1)
      _ = Q y' + ((4 + W : ℝ) : WithBot ℝ) := by rw [add_assoc, WithBot.coe_add]
      _ ≤ (Q y' + H y') + ((4 + W : ℝ) : WithBot ℝ) :=
        add_le_add_left (le_add_of_nonneg_right (h0 y')) _
      _ ≤ _ := add_le_add_left (top y') _

lemma unbot_abs {g h : WithBot ℝ} {c : ℝ} (hc : 0 ≤ c) (h1 : g ≤ h + (c : WithBot ℝ))
    (h2 : h ≤ g + (c : WithBot ℝ)) : |WithBot.unbotD 0 g - WithBot.unbotD 0 h| ≤ c := by
  cases g with
  | bot =>
    rw [WithBot.bot_add] at h2
    rw [le_bot_iff.1 h2, sub_self, abs_zero]
    exact hc
  | coe p =>
    cases h with
    | bot => exact (WithBot.coe_ne_bot (le_bot_iff.1 (by rwa [WithBot.bot_add] at h1))).elim
    | coe q =>
      have e1 : p ≤ q + c := by exact_mod_cast h1
      have e2 : q ≤ p + c := by exact_mod_cast h2
      change |p - q| ≤ c
      rw [abs_le]
      constructor <;> linarith

lemma launch_far {y : ℤ} (h : ¬ |y - a| ≤ 1) :
    launchArr stay move a F y = F y ∧ launchLab move a F lab y = lab y := by
  rw [abs_le] at h
  have h1 : ¬ y = a := by omega
  have h2 : ¬ (y = a - 1 ∨ y = a + 1) := by omega
  exact ⟨by unfold launchArr; rw [ite_eq_right h1, ite_eq_right h2],
    by unfold launchLab; rw [ite_eq_right h2]⟩

lemma launch_le (y : ℤ) : ∃ y', launchArr stay move a F y ≤ F y' + ((4 : ℝ) : WithBot ℝ) := by
  unfold launchArr
  split_ifs with h1 h2
  · exact ⟨a, by norm_num [stay]⟩
  · rcases le_total (F y) (F a + (move : WithBot ℝ)) with h | h
    · refine ⟨a, ?_⟩
      rw [max_eq_right h]
      exact add_le_add_right (WithBot.coe_le_coe.2 (by norm_num [move])) _
    · exact ⟨y, by rw [max_eq_left h]; exact le_add_four _⟩
  · exact ⟨y, le_add_four _⟩

lemma le_launch (y : ℤ) : F y ≤ launchArr stay move a F y := le_launchArr (by norm_num [stay])

lemma shift_nearFour (hf : ∀ x, ¬ |x - a| ≤ 1 → F' x = F x ∧ lab' x = lab x)
    (hv : ∀ x, ∃ x', F' x ≤ F x' + ((4 : ℝ) : WithBot ℝ)) :
    NearFour a (shiftArr F' lab') (shiftArr F lab) := by
  intro y
  by_cases hy : |y - a| ≤ 2
  · refine .inr ⟨hy, ?_⟩
    have hx (x : ℤ) : ∃ y', F' x ≤ shiftArr F lab y' + ((4 : ℝ) : WithBot ℝ) := by
      obtain ⟨x', h1⟩ := hv x
      obtain ⟨y', h2⟩ := Exchange.PriceIdentity.F_le_shiftArr_le (F := F) (lab := lab) x'
      exact ⟨y', h1.trans (add_le_add_left h2 _)⟩
    rcases Exchange.PriceIdentity.shiftArr_eq_opts (F := F') (lab := lab') y with h | h | h
    · exact ⟨y, by rw [h]; exact bot_le⟩
    · obtain ⟨y', h1⟩ := hx y; exact ⟨y', by rw [h]; exact h1⟩
    · obtain ⟨y', h1⟩ := hx (y + 1); exact ⟨y', by rw [h]; exact h1⟩
  · left
    rw [abs_le, not_and_or] at hy
    have h1 := hf y (by rw [abs_le]; omega)
    have h2 := hf (y + 1) (by rw [abs_le]; omega)
    rw [Exchange.PriceIdentity.shiftArr_congr_at h1.1 h2.1 h1.2 h2.2]

/-- The two orders of the shift and the launch differ by the continuation next to `a`. -/
lemma orders_near (hF : {y | F y ≠ ⊥}.Finite) (h0 : ∀ y, 0 ≤ H y) (hW0 : 0 ≤ W)
    (hW : ∀ y, |y - a| ≤ 2 → H y ≤ (W : WithBot ℝ)) :
    |WithBot.unbotD 0 (lastBot a F H lab) - WithBot.unbotD 0 (firstBot a F H lab)| ≤
      2 * (4 + W) := by
  have hc : 0 ≤ 4 + W := by linarith
  have hS : {y | shiftArr F lab y ≠ ⊥}.Finite := finite_shift hF
  have h1 : |WithBot.unbotD 0 (lastBot a F H lab) - WithBot.unbotD 0 (gSup (shiftArr F lab) H)| ≤
      4 + W := by
    refine unbot_abs hc (total_near hS h0 hW0 hW fun y => ?_)
      (total_near (finite_launch _ _ _ hS) h0 hW0 hW fun y => .inl (le_launch y))
    by_cases hy : |y - a| ≤ 1
    · exact .inr ⟨hy.trans (by norm_num), launch_le y⟩
    · exact .inl (launch_far (lab := lab) hy).1.le
  have h2 : |WithBot.unbotD 0 (firstBot a F H lab) - WithBot.unbotD 0 (gSup (shiftArr F lab) H)| ≤
      4 + W := by
    refine unbot_abs hc
      (total_near hS h0 hW0 hW (shift_nearFour (fun x hx => launch_far hx) launch_le))
      (total_near (finite_shift (finite_launch _ _ _ hF)) h0 hW0 hW
        (shift_nearFour (fun x hx => ⟨(launch_far (lab := lab) hx).1.symm, (launch_far hx).2.symm⟩)
          fun x => ⟨x, (le_launch x).trans (le_add_four _)⟩))
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Where neither `a` nor `a + 1` is reached, the two orders agree. -/
lemma orders_off (h1 : F a = ⊥) (h2 : F (a + 1) = ⊥) :
    lastBot a F H lab = firstBot a F H lab := by
  have hs : shiftArr F lab a = ⊥ := by
    unfold Exchange.PriceSample.shiftArr
    rw [h1, h2, ite_self, ite_self, max_self]
  unfold lastBot firstBot
  rw [launchArr_vacant hs, launchArr_vacant h1, label_vacant h1]

end Arrays

/-! ### The search depth bounds the continuation and the reach -/

section Clocks

variable {n : Counts} {m : Marks} {r hor : Time} {l : Ordered.Offers} {bp : ℝ}

/-- The search depth at an output over the horizon. -/
def dep (n : Counts) (hor : Time) (y : ℤ) : ℝ :=
  (scoreDepth n y (initialWindow hor) .output : ℝ)

lemma dep_nonneg (y : ℤ) : 0 ≤ dep n hor y := Nat.cast_nonneg _

lemma choice_of_pass {x y q : ℤ} (h : passage n m 0 r x y = (q : WithBot ℤ)) :
    (x - y, q) ∈ choices n m y (initialWindow r) .output := by
  change passage n m 0 r (y + (x - y)) y = ↑q
  rwa [add_sub_cancel]

lemma pval_stay (hn : good n) (hst : r ≤ hor) (y : ℤ) : 0 ≤ pval n m r hor y y := by
  have h := passage_stay (b := m) (y := y) hn hst
  unfold pval
  cases hp : passage n m r hor y y with
  | bot => rw [hp] at h; exact (WithBot.coe_ne_bot (le_bot_iff.1 h)).elim
  | coe q =>
    rw [hp] at h
    have h' : (0 : ℤ) ≤ q := by exact_mod_cast h
    exact WithBot.coe_le_coe.2 (Int.cast_nonneg h')

lemma cont_bounds (hn : good n) (he : exactDepth n) (hr : r ≤ hor) (y : ℤ) :
    0 ≤ hMax n m r y ∧ hMax n m r y ≤ ((4 * dep n hor y : ℝ) : WithBot ℝ) := by
  refine ⟨(pval_stay hn bot_le y).trans ((hMax_isGreatest hn r y).2 ⟨y, rfl⟩),
    csSup_le (range_nonempty _) ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  unfold pval
  cases hp : passage n m 0 r x y with
  | bot => exact bot_le
  | coe q =>
    have h1 := (real_choice_bound hn he (choice_of_pass hp)).2
    have h2 : (scoreDepth n y (initialWindow r) .output : ℝ) ≤ dep n hor y :=
      Nat.cast_le.2 (Speed.AffineTails.scoreDepth_le_of_time_le he hr)
    exact WithBot.coe_le_coe.2 (h1.trans (by linarith))

lemma reach_near (hn : good n) (he : exactDepth n) (hr : r ≤ hor) {y s : ℤ}
    (h : pval n m r hor y s ≠ ⊥) : |(y : ℝ) - s| ≤ 4 * dep n hor s := by
  have h1 := pval_cut_le (m := m) hn (bot_le : (0 : Time) ≤ r) hr y y s
  have h2 : pval n m r hor y s ≤ pval n m 0 hor y s :=
    (le_add_of_nonneg_left (pval_stay hn bot_le y)).trans h1
  have h3 : passage n m 0 hor y s ≠ ⊥ :=
    pval_ne_bot_iff.1 fun h' => h (le_bot_iff.1 (h' ▸ h2))
  obtain ⟨q, hq⟩ := WithBot.ne_bot_iff_exists.1 h3
  have h4 := (real_choice_bound hn he (choice_of_pass hq.symm)).1
  simpa [EndFixed.start, EndFixed.finish, dep] using h4

lemma fArr_near (hn : good n) (he : exactDepth n) (hr : r ≤ hor) {y : ℤ}
    (h : fArr n m r hor l bp y ≠ ⊥) : ∃ s ∈ refs l, |(y : ℝ) - s| ≤ 4 * dep n hor s := by
  by_cases h2 : pval n m r hor y l.j = ⊥
  · by_contra hno
    push Not at hno
    have h1 (k : Fin l.size) : pval n m r hor y (l.site k) = ⊥ := by
      by_contra hk
      exact absurd (reach_near hn he hr hk) (not_le.2 (hno _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))))
    exact h (by simp [fArr, dA, dJ, h1, h2])
  · exact ⟨l.j, Finset.mem_insert_self _ _, reach_near hn he hr h2⟩

/-- The jump at every site is at most four times the sum of the one-cell majorants. -/
lemma jump_maj {Ω : Type*} {N : Ω → Counts} {ω : Ω} (hn : good (N ω)) (he : exactDepth (N ω))
    (hr : r ≤ hor) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) :
    |jumpAt (N ω) r hor l bp a| ≤ 4 * ∑ s ∈ refs l, maj N hor a s ω := by
  have h0 : ∀ s ∈ refs l, 0 ≤ maj N hor a s ω := fun s _ => maj_nonneg hor a s ω
  by_cases ha : fArr (N ω) edgeMarks r hor l bp a = ⊥ ∧
      fArr (N ω) edgeMarks r hor l bp (a + 1) = ⊥
  · have hz : jumpAt (N ω) r hor l bp a = 0 := by
      unfold jumpAt
      dsimp only
      rw [orders_off ha.1 ha.2, sub_self]
    rw [hz, abs_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg h0)
  have hd : ∃ s ∈ refs l, |(a : ℝ) - s| ≤ 4 * dep (N ω) hor s + 2 := by
    rcases not_and_or.1 ha with h | h
    · obtain ⟨s, hs, h1⟩ := fArr_near hn he hr h
      exact ⟨s, hs, by linarith⟩
    · obtain ⟨s, hs, h1⟩ := fArr_near hn he hr h
      refine ⟨s, hs, ?_⟩
      push_cast at h1
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
  obtain ⟨s, hs, hd⟩ := hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum h0 hs) (by norm_num))
  set W : ℝ := ∑ i ∈ Finset.Icc (-2 : ℤ) 2, 4 * dep (N ω) hor (a + i) with hW
  have hterm : ∀ i ∈ Finset.Icc (-2 : ℤ) 2, 0 ≤ 4 * dep (N ω) hor (a + i) :=
    fun i _ => mul_nonneg (by norm_num) (dep_nonneg _)
  have hW0 : 0 ≤ W := Finset.sum_nonneg hterm
  have hj : |jumpAt (N ω) r hor l bp a| ≤ 2 * (4 + W) := by
    refine orders_near (finite_fArr hn) (fun y => (cont_bounds hn he hr y).1) hW0 fun y hy => ?_
    refine (cont_bounds hn he hr y).2.trans (WithBot.coe_le_coe.2 ?_)
    have hm : y - a ∈ Finset.Icc (-2 : ℤ) 2 := by
      rw [abs_le] at hy
      exact Finset.mem_Icc.2 hy
    have h := Finset.single_le_sum hterm hm
    simpa only [add_sub_cancel] using h
  refine hj.trans ?_
  set p : ℝ := dep (N ω) hor s with hp
  have hp0 : 0 ≤ p := dep_nonneg s
  have hone : 1 ≤ Real.exp 2 * Real.exp (-|(a : ℝ) - (s : ℝ)|) * Real.exp (4 * p) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have hmul (x : ℤ) : Real.exp (4 * p) * (4 * dep (N ω) hor x) ≤ ex N hor s ω + ex N hor x ω := by
    have h2 : 4 * dep (N ω) hor x ≤ Real.exp (4 * dep (N ω) hor x) := by
      linarith [Real.add_one_le_exp (4 * dep (N ω) hor x)]
    have e1 : ex N hor s ω = Real.exp (4 * p) ^ 2 := by
      change Real.exp (8 * p) = _
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have e2 : ex N hor x ω = Real.exp (4 * dep (N ω) hor x) ^ 2 := by
      change Real.exp (8 * dep (N ω) hor x) = _
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [e1, e2]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (4 * p)).le
    nlinarith [sq_nonneg (Real.exp (4 * p) - Real.exp (4 * dep (N ω) hor x)),
      sq_nonneg (Real.exp (4 * p)), sq_nonneg (Real.exp (4 * dep (N ω) hor x))]
  have hsum : Real.exp (4 * p) * (1 + W) ≤
      6 * ex N hor s ω + ∑ i ∈ Finset.Icc (-2 : ℤ) 2, ex N hor (a + i) ω := by
    rw [mul_add, mul_one, hW, Finset.mul_sum]
    have h1 : Real.exp (4 * p) ≤ ex N hor s ω :=
      Real.exp_le_exp.2 (by change 4 * p ≤ 8 * p; linarith)
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.Icc (-2 : ℤ) 2) => hmul (a + i)
    rw [Finset.sum_add_distrib, Finset.sum_const,
      show (Finset.Icc (-2 : ℤ) 2).card = 5 by decide, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  have hc0 : 0 ≤ Real.exp 2 * Real.exp (-|(a : ℝ) - (s : ℝ)|) := by positivity
  have h3 := mul_le_mul_of_nonneg_right hone (by linarith : 0 ≤ 1 + W)
  have h4 := mul_le_mul_of_nonneg_left hsum hc0
  unfold maj
  nlinarith [h3, h4]

end Clocks

/-- The absolute jumps, summed over the sites, have a finite mean. -/
theorem jumpMean : JumpMean := by
  intro Ω _ P _ N hN hor l
  have hMC := Mix.all_marked hN
  have hq : (1 - (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞)) ≠ 0 :=
    (tsub_pos_of_lt Exchange.PriceIdentity.qpos_lt_one).ne'
  have hm := fun a s => maj_lintegral hMC hor a s
  refine ⟨ENNReal.ofReal 4 * ∑ _s ∈ refs l, ENNReal.ofReal (22 * envK hor * Real.exp 2) *
    (2 * (1 - (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞))⁻¹), ?_, fun bp r hr => ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun _ _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 hq)))
  have h1 : ∫⁻ ω, (∑' a : ℤ, ENNReal.ofReal |jumpAt (N ω) r hor l bp a|) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal 4 *
        (∑ s ∈ refs l, ∑' a : ℤ, ENNReal.ofReal (maj N hor a s ω)) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [search_event hN] with ω hω
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => maj_nonneg hor a s ω,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (jump_maj hω.1 hω.2 hr l bp a)
  refine h1.trans ?_
  rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun s _ =>
    AEMeasurable.tsum fun a => (hm a s).1)]
  refine mul_le_mul_right ?_ _
  rw [lintegral_finsetSum' _ fun s _ => AEMeasurable.tsum fun a => (hm a s).1]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [lintegral_tsum fun a => (hm a s).1]
  refine (tsum_le_tsum fun a => (hm a s).2).trans
    (Exchange.PriceIdentity.tsum_ofReal_exp_le _ ?_ s)
  have := (Real.exp_pos (Real.exp 8 * (24 * (hor : ℝ)))).le
  unfold envK
  positivity

end TetrominoDeposition.Bar
