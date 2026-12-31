/-
Le Chen. Proof of SiteChange, the law: the count and the chosen winner read from the clock
field, and the return of one choice to the original law. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateReplacementClosure
public import TetrominoDeposition.Cell.FixedCountMeas
public import TetrominoDeposition.Cell.FixedRecoveryTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition Redraw BoxRedraw Slab

universe u

namespace SiteChange

/-- The board of the search from (t,y) to the time s, read in a box. -/
def board (t s : Time) (y : ℤ) (q : ℕ) (x : ClockField) : Board :=
  search y 0 (keepOrdinary (fieldWord (-q : ℤ) (2*q+2) (t-s) (prefixAt s x)))

lemma board_meas {E : Type*} [MeasurableSpace E] (t s : Time) (y : ℤ) (q : ℕ)
    (F : Board → Profile ℝ → E) :
    Measurable fun x => F (board t s y q x) (LateReturn.reward x s q) := by
  let _ : MeasurableSpace (List Launch) := ⊤
  have : MeasurableSingletonClass (List Launch) := ⟨fun _ => trivial⟩
  let f := fun p : List Launch × List Launch =>
    F (search y 0 (keepOrdinary p.1))
      ((p.2.map (restore (-q : ℤ) (2*q+2))).foldr readRow fun _ => 0)
  exact (measurable_of_countable f).comp
    (((fieldWord_meas (-q : ℤ) (2*q+2) (t-s)).comp
      (restart_meas (fun _ => s))).prodMk (fieldWord_meas (-q : ℤ) (2*q+2) s))

variable {n : Counts} {t s : Time}

lemma board_stable (hn : good n) (hst : s ≤ t) (b : Bits) (y : ℤ) :
    ∀ᶠ q : ℕ in atTop, board t s y q (fieldOf n b) = right n (marks b) t s y ∧
      ∀ i, right n (marks b) t s y i ≠ ⊥ →
        LateReturn.reward (fieldOf n b) s q i = rest n (marks b) s i := by
  have hf := starts_finite (b := marks b) (y := y) hn hst
  filter_upwards [FixedCount.search_eventually hn hst b y,
    hf.eventually_all.mpr fun i _ => (rest_line hn b s i).2] with q hq he
  refine ⟨?_,fun i hi => ?_⟩
  · rw [board, prefixAt, fieldWord_restart _ _ hn.1 _ hst]
    exact hq
  · rw [LateReturn.reward, fieldWord_box _ _ hn.1, ← raw_word _ _ hn.1]
    exact he i (fun e => hi (by simp [right, e, IncrementSupply.lift]))

lemma right_value (hn : good n) (hst : s ≤ t) (b : Marks) (y : ℤ) :
    evaluates (right n b t s y) (rest n b s) (rest n b t y) := by
  have g := lineBoard_value hn hst b y 0 (rest n b s)
  have eq : lineBoard n b s t y 0 = right n b t s y := by
    funext i
    simp [lineBoard, right]
  rw [eq, ← rest_flow hn, ← flow_comp reads_real hn b Competition.flat (show (0:Time) ≤ s from bot_le) hst,
    rest_flow hn, rest_flow hn, zero_add] at g
  exact g

/-- The winner at the time s, by a fixed rule. -/
def place (n : Counts) (b : Marks) (t s : Time) (y : ℤ) : ℤ :=
  LateReturn.winner (right n b t s y) (rest n b s)

lemma place_wins (hn : good n) (hst : s ≤ t) (b : Marks) (y : ℤ) :
    place n b t s y ∈ FixedCount.sites n b t s y 0 := by
  have g := LateReturn.winner_spec (right_value hn hst b y)
  change ((rest n b t y - 0 : ℝ) : WithBot ℝ) ≤ _
  rw [sub_zero]
  exact g.ge

/-- The number of sites within x of the best. -/
def size (Z : Board) (f : Profile ℝ) (x : ℝ) : ℕ :=
  {i : ℤ | ((worth Z f - x : ℝ) : Value) ≤ Z i + (f i : Value)}.ncard

lemma size_congr {Z : Board} {f g : Profile ℝ} (he : ∀ i, Z i ≠ ⊥ → f i = g i) (x : ℝ) :
    size Z f x = size Z g x := by
  unfold size
  rw [worth_congr he]
  congr 1
  ext i
  by_cases hi : Z i = ⊥
  · simp [hi]
  · simp only [mem_ofPred_eq, he i hi]

/-- The count, read from the field. -/
def number (t s : Time) (y : ℤ) (x : ℝ) (f : ClockField) : ℝ≥0∞ :=
  liminf (fun q : ℕ => (size (board t s y q f) (LateReturn.reward f s q) x : ℝ≥0∞)) atTop

lemma number_meas (t s : Time) (y : ℤ) (x : ℝ) : Measurable (number t s y x) :=
  Measurable.liminf fun q => board_meas t s y q fun Z r => (size Z r x : ℝ≥0∞)

lemma number_line (hn : good n) (hst : s ≤ t) (b : Bits) (y : ℤ) (x : ℝ) :
    number t s y x (fieldOf n b) = FixedCount.count n (marks b) t s y x := by
  refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [board_stable hn hst b y] with q hq
  rw [hq.1, size_congr hq.2, size, worth_eq (right_value hn hst (marks b) y)]
  rfl

/-- The fields whose winner is within d of i. -/
def placed (t s : Time) (y i : ℤ) (d : ℕ) : Set ClockField :=
  {f | ∀ᶠ q : ℕ in atTop,
    |i - LateReturn.winner (board t s y q f) (LateReturn.reward f s q)| ≤ (d:ℤ)}

lemma placed_meas (t s : Time) (y i : ℤ) (d : ℕ) : MeasurableSet (placed t s y i d) := by
  let F := fun (Z : Board) (r : Profile ℝ) => |i - LateReturn.winner Z r| ≤ (d:ℤ)
  have e : placed t s y i d = ⋃ m : ℕ, ⋂ q : ℕ, ⋂ (_ : m ≤ q),
      {f | F (board t s y q f) (LateReturn.reward f s q)} := by
    ext f
    simp only [placed, mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter, F]
  rw [e]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q =>
    MeasurableSet.iInter fun _ => measurableSet_setOfPred.mpr (board_meas t s y q F)

lemma placed_line (hn : good n) (hst : s ≤ t) (b : Bits) (y i : ℤ) (d : ℕ) :
    fieldOf n b ∈ placed t s y i d ↔ |i - place n (marks b) t s y| ≤ (d:ℤ) := by
  have h : ∀ᶠ q : ℕ in atTop, LateReturn.winner (board t s y q (fieldOf n b))
      (LateReturn.reward (fieldOf n b) s q) = place n (marks b) t s y := by
    filter_upwards [board_stable hn hst b y] with q hq
    rw [hq.1, LateReturn.winner_congr hq.2, place]
  constructor
  · intro g
    obtain ⟨q,h₁,h₂⟩ := (Filter.Eventually.and g h).exists
    rwa [h₂] at h₁
  · intro g
    change ∀ᶠ q : ℕ in atTop, _
    filter_upwards [h] with q hq
    rwa [hq]

/-- The pairs of an old and a new field from which the site and the count are recovered. -/
def good_pair (t s : Time) (y i : ℤ) (d : ℕ) (h h' : ℝ) : Set (ClockField × ClockField) :=
  {p | p.2 ∈ placed t s y i d ∧ number t s y h p.1 ≤ number t s y h' p.2 + d}

lemma pair_meas (t s : Time) (y i : ℤ) (d : ℕ) (h h' : ℝ) :
    MeasurableSet (good_pair t s y i d h h') :=
  (measurable_snd (placed_meas t s y i d)).inter
    (measurableSet_le ((number_meas t s y h).comp measurable_fst)
      (((number_meas t s y h').comp measurable_snd).add_const _))

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma place_meas (hc : MarkedClocks α μ N M) (hst : s ≤ t) (y : ℤ) :
    AEMeasurable (fun w => place (N w) (marks (M w)) t s y) μ := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (fun q : ℕ => ((board_meas t s y q LateReturn.winner).comp (clocks_meas hc)).aemeasurable) ?_
  filter_upwards [search_event hc.1] with w hw
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [board_stable hw.1 hst (M w) y] with q hq
  simp only [Function.comp_apply, clocksOf, hq.1]
  exact (LateReturn.winner_congr hq.2).symm

/-- The draws of new clocks in the box that give a good pair. -/
def draws (N : Ω → Counts) (M : Ω → Bits) (D : Set (ClockField × ClockField)) (S : Set ℤ)
    (a e : Time) : Set (Ω × Ω) :=
  {p | (clocksOf N M p.1,redraw S a e (clocksOf N M p.1) (clocksOf N M p.2)) ∈ D}

omit [IsProbabilityMeasure μ] in
lemma draws_meas (hc : MarkedClocks α μ N M) {D : Set (ClockField × ClockField)}
    (hD : MeasurableSet D) (S : Set ℤ) (a e : Time) : MeasurableSet (draws N M D S a e) := by
  have m := clocks_meas hc
  have m₁ : Measurable fun p : Ω × Ω => clocksOf N M p.1 := m.comp measurable_fst
  have m₂ : Measurable fun p : Ω × Ω => clocksOf N M p.2 := m.comp measurable_snd
  exact (m₁.prodMk ((redraw_meas S a e).comp (m₁.prodMk m₂))) hD

omit [IsProbabilityMeasure μ] in
/-- Draws that put the field in W are good pairs, so the choice treats this field. -/
lemma often {D : Set (ClockField × ClockField)} {S : Set ℤ} {a e : Time} {w : Ω}
    {W : Set ClockField} {A x z : ℝ} (hA : 1 ≤ A) (hx : z ≤ A*x)
    (hreal : ∀ᵐ v ∂μ, ∃ (n' : Counts) (b' : Bits), good n' ∧ Quiet n' a ∧
      redraw S a e (clocksOf N M w) (clocksOf N M v) = fieldOf n' b')
    (hprob : ENNReal.ofReal (Real.exp (-z)) ≤
      μ {v | redraw S a e (fieldOf (N w) (M w)) (fieldOf (N v) (M v)) ∈ W})
    (hdet : ∀ (n' : Counts) (b' : Bits), good n' → Quiet n' a →
      (∃ f, fieldOf n' b' = redraw S a e (fieldOf (N w) (M w)) f) → fieldOf n' b' ∈ W →
      (fieldOf (N w) (M w),fieldOf n' b') ∈ D) :
    1 ≤ ENNReal.ofReal (A * Real.exp (A * x)) * μ (Prod.mk w ⁻¹' draws N M D S a e) := by
  have k : ENNReal.ofReal (Real.exp (-z)) ≤ μ (Prod.mk w ⁻¹' draws N M D S a e) := by
    refine hprob.trans (measure_mono_ae ?_)
    filter_upwards [hreal] with v hv hW
    obtain ⟨n',b',hn',hq,he⟩ := hv
    change (clocksOf N M w,redraw S a e (clocksOf N M w) (clocksOf N M v)) ∈ D
    have hW : fieldOf n' b' ∈ W := by rw [← he]; exact hW
    rw [he]
    exact hdet n' b' hn' hq ⟨_,he.symm⟩ hW
  calc (1:ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (A * Real.exp (A*x) * Real.exp (-z)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc, ← Real.exp_add]
      exact one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp (by linarith))
    _ = ENNReal.ofReal (A * Real.exp (A*x)) * ENNReal.ofReal (Real.exp (-z)) :=
      ENNReal.ofReal_mul (by positivity)
    _ ≤ _ := by gcongr

/-- One choice, returned to the original law. The gate reads the clocks after p,
which the change does not touch. -/
theorem pay (hc : MarkedClocks α μ N M) (hst : s ≤ t) (y i : ℤ) (d j : ℕ) (h h' : ℝ)
    (S : Set ℤ) {a e p : Time} (hae : a ≤ e) (hep : e ≤ p) {G : Set ClockField}
    (hG : MeasurableSet G) {K : ℝ≥0∞} (hK : K ≠ ⊤) {T : Set Ω}
    (hT : ∀ w ∈ T, 1 ≤ K * μ (Prod.mk w ⁻¹' draws N M (good_pair t s y i d h h') S a e)) :
    FixedCount.charge μ (gate N M p G ∩ T)
        (fun w => FixedCount.count (N w) (marks (M w)) t s y h) 0 j ≤
      K * FixedCount.charge μ
        (gate N M p G ∩ {w | |i - place (N w) (marks (M w)) t s y| ≤ (d:ℤ)})
        (fun w => FixedCount.count (N w) (marks (M w)) t s y h') d j := by
  let X := clocksOf N M
  have m : Measurable X := clocks_meas hc
  let Y : Ω × Ω → ClockField := fun z => redraw S a e (X z.1) (X z.2)
  have mY : Measurable Y :=
    (redraw_meas S a e).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))
  let E : Set ClockField := prefixAt p ⁻¹' G ∩ placed t s y i d
  have hE : MeasurableSet E := ((restart_meas fun _ => p) hG).inter (placed_meas t s y i d)
  let H : ClockField → ℝ≥0∞ := E.indicator fun f => (number t s y h' f + d)^j
  have mH : Measurable H := (((number_meas t s y h').add_const _).pow_const j).indicator hE
  have key : ∀ᵐ w ∂μ, (gate N M p G ∩ T).indicator
      (fun w => ((FixedCount.count (N w) (marks (M w)) t s y h : ℝ≥0∞) + (0:ℕ))^j) w ≤
        K * ∫⁻ v, H (Y (w,v)) ∂μ := by
    filter_upwards [search_event hc.1] with w hw
    by_cases hwT : w ∈ gate N M p G ∩ T
    swap
    · rw [indicator_of_notMem hwT]; exact bot_le
    rw [indicator_of_mem hwT, Nat.cast_zero, add_zero, ← number_line hw.1 hst]
    let D := Prod.mk w ⁻¹' draws N M (good_pair t s y i d h h') S a e
    have mD : MeasurableSet D :=
      measurable_prodMk_left (draws_meas hc (pair_meas t s y i d h h') S a e)
    calc number t s y h (fieldOf (N w) (M w))^j
        ≤ (K * μ D) * number t s y h (fieldOf (N w) (M w))^j :=
          le_mul_of_one_le_left bot_le (hT w hwT.2)
      _ = K * ∫⁻ v, D.indicator (fun _ => number t s y h (fieldOf (N w) (M w))^j) v ∂μ := by
          rw [lintegral_indicator_const mD, mul_assoc, mul_comm (μ D)]
      _ ≤ _ := by
          refine mul_le_mul_right (lintegral_mono fun v => ?_) _
          by_cases hv : v ∈ D
          swap
          · rw [indicator_of_notMem hv]; exact bot_le
          have hv' : Y (w,v) ∈ placed t s y i d ∧
              number t s y h (X w) ≤ number t s y h' (Y (w,v)) + d := hv
          have hYE : Y (w,v) ∈ E := by
            refine ⟨?_,hv'.1⟩
            have g : prefixAt p (redraw S a e (X w) (X v)) = prefixAt p (X w) :=
              redraw_prefix hae hep (field_sites hw.1.1 _) _
            change prefixAt p (redraw S a e (X w) (X v)) ∈ G
            rw [g]
            exact hwT.1
          rw [indicator_of_mem hv]
          change _ ≤ E.indicator _ (Y (w,v))
          rw [indicator_of_mem hYE]
          exact pow_le_pow_left₀ bot_le hv'.2 j
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_const_mul' _ _ hK]
  refine mul_le_mul_right (le_of_eq ?_) _
  calc (∫⁻ w, ∫⁻ v, H (Y (w,v)) ∂μ ∂μ) = ∫⁻ z, H (Y z) ∂(μ.prod μ) :=
        (lintegral_prod _ (mH.comp mY).aemeasurable).symm
    _ = ∫⁻ f, H f ∂((μ.prod μ).map Y) := (lintegral_map mH mY).symm
    _ = ∫⁻ f, H f ∂(μ.map X) := by rw [redraw_law hc S hae]
    _ = ∫⁻ w, H (X w) ∂μ := lintegral_map mH m
    _ = _ := by
      refine lintegral_congr_ae ?_
      filter_upwards [search_event hc.1] with w hw
      have e₁ : X w ∈ E ↔
          w ∈ gate N M p G ∩ {w | |i - place (N w) (marks (M w)) t s y| ≤ (d:ℤ)} :=
        and_congr Iff.rfl (placed_line hw.1 hst (M w) y i d)
      by_cases hwE : X w ∈ E
      · rw [indicator_of_mem (e₁.1 hwE)]
        change E.indicator _ (X w) = _
        rw [indicator_of_mem hwE]
        change (number t s y h' (fieldOf (N w) (M w)) + d)^j = _
        rw [number_line hw.1 hst]
      · rw [indicator_of_notMem fun k => hwE (e₁.2 k)]
        exact indicator_of_notMem hwE _

/-- The event that a site is counted. -/
lemma counted_null (hc : MarkedClocks α μ N M) (hst : s ≤ t) (y i : ℤ) (x : ℝ) :
    NullMeasurableSet {w | i ∈ FixedCount.sites (N w) (marks (M w)) t s y x} μ := by
  let F := fun (Z : Board) (r : Profile ℝ) => ((worth Z r - x : ℝ) : Value) ≤ Z i + (r i : Value)
  let V : Set ClockField := ⋃ m : ℕ, ⋂ q : ℕ, ⋂ (_ : m ≤ q),
      {f | F (board t s y q f) (LateReturn.reward f s q)}
  have hV : MeasurableSet V :=
    MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q =>
      MeasurableSet.iInter fun _ => measurableSet_setOfPred.mpr (board_meas t s y q F)
  refine ((clocks_meas hc) hV).nullMeasurableSet.congr ?_
  filter_upwards [search_event hc.1] with w hw
  have h : ∀ᶠ q : ℕ in atTop, (F (board t s y q (clocksOf N M w))
      (LateReturn.reward (clocksOf N M w) s q) ↔
        i ∈ FixedCount.sites (N w) (marks (M w)) t s y x) := by
    filter_upwards [board_stable hw.1 hst (M w) y] with q hq
    simp only [F, clocksOf]
    rw [hq.1, worth_congr hq.2, worth_eq (right_value hw.1 hst _ y)]
    by_cases hi : right (N w) (marks (M w)) t s y i = ⊥
    · simp [FixedCount.sites, hi]
    · rw [hq.2 i hi]; rfl
  change clocksOf N M w ∈ V ↔ _
  simp only [V, mem_iUnion, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨m₀,hm⟩
    obtain ⟨q,h₁,h₂⟩ := (h.and (eventually_ge_atTop m₀)).exists
    exact h₁.1 (hm q h₂)
  · intro g
    obtain ⟨m₀,hm⟩ := eventually_atTop.1 h
    exact ⟨m₀,fun q hq => (hm q hq).2 g⟩

end SiteChange

end TetrominoDeposition.Cell
