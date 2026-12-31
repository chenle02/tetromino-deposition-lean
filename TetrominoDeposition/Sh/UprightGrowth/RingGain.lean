/-
Le Chen. I1. Book, Chapter 20. Adapted for move reward 3/4 from Sh/RingGain.
-/
module
public import TetrominoDeposition.Sh.UprightGrowth.RingDetect
public import TetrominoDeposition.Cell.GridControlClosure
public import TetrominoDeposition.Cell.UniformTieSet
public import TetrominoDeposition.Cell.PaymentLimit

@[expose] public section
noncomputable section
set_option autoImplicit false

open Function Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace TetrominoDeposition.Sh.Upright.Growth

open Graphical Cell MoveSearch Turn
open Cell.Competition (supplied sliceWidth slice_width smallWindows small_meas sourceRadius
  source_bound deepWord deep_price deep_meas price_decay shallow_word price_indicator
  payment_limit keepOrdinary)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

def meetingWindow (v : ℝ) (t : Time) (n : ℕ) (b : ℝ) (c : Counts) : Prop :=
  barAncestor v 0 t c 0 = barAncestor v 0 t c n ∧
    let x := score (3/4) c full 0 (initialWindow t) .output v
    let r := score (3/4) c full n (initialWindow t) .output v + b
    x < r ∧ r < x + 1 / 4

/-- **L6 of the first inequality in E1.** The set G of good lists
depends only on the age. It is chosen before the clocks, the slope,
the distance and the price, so the bound can be integrated in b. -/
def BarRingGain : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : Time, 2 ≤ t → ∃ G : Set Counts,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      NullMeasurableSet {ω | N ω ∈ G} P ∧ P.real {ω | N ω ∉ G} ≤ C / (t : ℝ) ^ 2 ∧
      ∀ v : ℝ, 0 ≤ v → ∀ n : ℕ, 1 ≤ n → ∀ b : ℝ,
        let U := tiltedHinge P N t v
        let E := {ω | N ω ∈ G ∧ meetingWindow v t n b (N ω)}
        NullMeasurableSet E P ∧
          c / Real.log (2 + (t : ℝ)) * P.real E ≤ U (n+1) b - U n b

namespace Turn

/-- The good lists: small windows near the origin and a backward search of linear depth. -/
def goodRings (T : Time) (m : ℕ) : Set Counts :=
  {n | smallWindows n T (sourceRadius T) m ∧ (cellSearch n 0 T 0 : ℝ) ≤ 10 * (T:ℝ)}

lemma good_null (hN : Clocks P N) (T : Time) (m : ℕ) :
    NullMeasurableSet {ω | N ω ∈ goodRings T m} P := by
  have e : {ω | N ω ∈ goodRings T m} =
      {ω | smallWindows (N ω) T (sourceRadius T) m} ∩ (deepWord N T)ᶜ := by
    ext ω
    simp [goodRings,deepWord]
  rw [e]
  exact (small_meas hN T _ _).nullMeasurableSet.inter (deep_meas hN T).compl

lemma good_miss (hN : Clocks P N) (T : Time) (m : ℕ) :
    P.real {ω | N ω ∉ goodRings T m} ≤
      P.real {ω | ¬smallWindows (N ω) T (sourceRadius T) m} + Real.exp (-(T:ℝ)) := by
  have hs : {ω | N ω ∉ goodRings T m} ⊆
      {ω | ¬smallWindows (N ω) T (sourceRadius T) m} ∪ deepWord N T := by
    intro ω h
    by_cases g : smallWindows (N ω) T (sourceRadius T) m
    · exact .inr (not_le.mp fun k => h ⟨g,k⟩)
    · exact .inl g
  exact (measureReal_mono hs).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (deep_price hN T)))

lemma window_null (hr : BarReader.{u}) (hN : Clocks P N) (v : ℝ) (t : Time) (n : ℕ) (b : ℝ) :
    NullMeasurableSet {ω | meetingWindow v t n b (N ω)} P := by
  have a (i : ℤ) : AEMeasurable (fun ω => barAncestor v 0 t (N ω) i) P :=
    (measurable_pi_apply i).comp_aemeasurable (hr Ω P N hN v t)
  have s (i : ℤ) : AEMeasurable (field N t v i) P :=
    (field_int hN t v i).aestronglyMeasurable.aemeasurable
  exact (nullMeasurableSet_eq_fun (a 0) (a n)).inter
    ((nullMeasurableSet_lt (s 0) ((s n).add_const b)).inter
      (nullMeasurableSet_lt ((s n).add_const b) ((s 0).add_const (1/4))))

lemma box_payment (hA : AnchorLayer.{u}) (hN : Clocks P N) {T : Time} (hT : 2 ≤ T)
    {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 ≤ v) (b : ℝ) (r m : ℕ) {q : ℕ} (hq : r + 1 ≤ q) :
    1/2 * oneShare 1 (sliceWidth T) m * P.real {ω | priceWindow n v b (boxLetters q (N ω) T) ∧
        nearJoin n v r (boxLetters q (N ω) T) ∧ smallWindows (N ω) T r m} ≤
      ∫ ω, boxGain (3/4) n v b T q (N ω) full ∂P := by
  have hB : MarkedClocks 1 P N fun _ => full := Cell.all_true (inputs hN)
  have hy : (1:ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨hi,h₀⟩ := (box_avg hA hN T v b hn).1 q
  have g := ring_grid hB hT (-q : ℤ) (2*q+2) hy hv b r m (by omega) (by push_cast; omega)
  have k := price_indicator (δ := 1/2) (fun ω => boxGain (3/4) n v b T q (N ω) full) hi h₀
    (by norm_num) {ω | halfGain (-q : ℤ) (2*q+2) n v b (supplied (-q : ℤ) (2*q+2) (N ω) full T)}
    ∅ (fun ω h _ => h)
  rw [measureReal_empty,mul_zero,add_zero] at k
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left g (by norm_num)).trans k

lemma line_payment (ho : BarOptimal) (hA : AnchorLayer.{u}) (hN : Clocks P N) {T : Time} (hT : 2 ≤ T)
    {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 ≤ v) (b : ℝ) (m : ℕ) :
    1/2 * oneShare 1 (sliceWidth T) m *
        P.real {ω | N ω ∈ goodRings T m ∧ meetingWindow v T n b (N ω)} ≤
      tiltedHinge P N T v (n+1) b - tiltedHinge P N T v n b := by
  have hy : (1:ℤ) ≤ n := by exact_mod_cast hn
  let r := sourceRadius T
  refine payment_limit (mul_nonneg (by norm_num) (share_nonneg _ _ _))
    ((tendsto_add_atTop_iff_nat (r+1)).mpr (box_avg hA hN T v b hn).2)
    (E := fun q => {ω | priceWindow n v b (boxLetters (q+(r+1)) (N ω) T) ∧
      nearJoin n v r (boxLetters (q+(r+1)) (N ω) T) ∧ smallWindows (N ω) T r m}) ?_
    (fun q => box_payment hA hN hT hn hv b r m (Nat.le_add_left _ _))
  filter_upwards [search_event hN] with ω hω
  rintro ⟨⟨hs,hd⟩,ha,hw⟩
  have hr : 2 * cellSearch (N ω) 0 T 0 + 1 ≤ r := shallow_word hT (not_lt.mpr hd)
  have k := (window_read hω.1 n v b T hw).and (detected ho hω.1 hω.2 hy v T hr ha)
  exact ((tendsto_add_atTop_nat (r+1)).eventually k).mono fun q h => ⟨h.1,h.2,hs⟩

lemma log_large {T : Time} (hT : 2 ≤ T) : 1 ≤ Real.log (2 + (T:ℝ)) := by
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_three]

lemma share_lower {T : Time} (hT : 2 ≤ T) {m : ℕ} {C : ℝ} (hC : 0 < C)
    (hm : (m:ℝ) ≤ C * Real.log (2 + (T:ℝ))) :
    Real.exp (-1) / (4 * (C+1)) / Real.log (2 + (T:ℝ)) ≤
      1/2 * oneShare 1 (sliceWidth T) m := by
  have hl := log_large hT
  obtain ⟨h₁,h₂⟩ := slice_width hT
  have h₂ : (sliceWidth T:ℝ) ≤ 1 := by exact_mod_cast h₂
  have he : Real.exp (-1) ≤ Real.exp (-(sliceWidth T:ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have k : Real.exp (-1) * (1/2) ≤ Real.exp (-(sliceWidth T:ℝ)) * sliceWidth T :=
    mul_le_mul he h₁ (by norm_num) (Real.exp_pos _).le
  have hd : (m:ℝ) + 1 ≤ (C+1) * Real.log (2 + (T:ℝ)) := by linarith
  have q := div_le_div₀ (by positivity) k (by positivity : (0:ℝ) < (m:ℝ)+1) hd
  unfold oneShare
  rw [Icc.coe_one,mul_one]
  have e : Real.exp (-1) / (4 * (C+1)) / Real.log (2 + (T:ℝ)) =
      1/2 * (Real.exp (-1) * (1/2) / ((C+1) * Real.log (2 + (T:ℝ)))) := by
    have : Real.log (2 + (T:ℝ)) ≠ 0 := by linarith
    field_simp
    norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_left q (by norm_num)

end Turn

/-- **L6**, from Q0. -/
theorem barRingGain (ho : BarOptimal) (hr : BarReader.{u}) (hA : AnchorLayer.{u}) : BarRingGain.{u} := by
  obtain ⟨_,C,_,hC,hc⟩ := gridControl.{u} 22 2 (by norm_num) (by norm_num)
  let K : ℝ := (⌈(2:ℝ)⌉₊.factorial : ℝ)
  have hK : 0 < K := by positivity
  refine ⟨Real.exp (-1) / (4 * (C+1)),C+K,by positivity,by positivity,?_⟩
  intro t ht
  obtain ⟨m,hm,_,hs⟩ := hc t ht
  refine ⟨goodRings t m,?_⟩
  intro Ω _ P _ N hN
  refine ⟨good_null hN t m,?_,?_⟩
  · have k := (good_miss hN t m).trans (add_le_add (hs _ (source_bound ht) Ω P N hN)
      (price_decay 2 t ht))
    rw [← add_mul,Real.rpow_neg t.coe_nonneg,Real.rpow_two,← div_eq_mul_inv] at k
    exact k
  · intro v hv n hn b U E
    exact ⟨(good_null hN t m).inter (window_null hr hN v t n b),
      (mul_le_mul_of_nonneg_right (share_lower ht hC hm) measureReal_nonneg).trans
        (line_payment ho hA hN ht hn hv b m)⟩

end TetrominoDeposition.Sh.Upright.Growth
