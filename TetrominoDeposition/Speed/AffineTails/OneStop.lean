/-
Le Chen. Unit (iii) AffineTails: box family and first-passage one-stop bound.
A high window score on `(c, t]` for a witness output `y` joins to a fresh
extension leg on `(0, c]` ending at its maximizing input site `x` (exact additivity
of centred window scores at maximizing witnesses). Unless the extension leg is
too negative (probability bounded by `hn` and Markov, uniformly in duration), the
union window `(0, t]` has high score at output `y`, where `box_bound_ratio` bounds
its probability by `C_b / M`.
-/
module

public import TetrominoDeposition.Speed.AffineTails.MeasIndep
public import TetrominoDeposition.Speed.AffineTails.BoxSpecialize

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits} {α : unitInterval}

/-- Integer interval `[iL, (i+1)L)` as a `Finset`. -/
def boxI (L : ℕ) (i : ℤ) : Finset ℤ := Finset.Ico (i * (L : ℤ)) ((i + 1) * (L : ℤ))

lemma boxI_card {L : ℕ} (_hL : 1 ≤ L) (i : ℤ) : (boxI L i).card = L := by
  have e : (i + 1) * (L : ℤ) - i * (L : ℤ) = (L : ℤ) := by ring
  rw [boxI, Int.card_Ico, e, Int.toNat_natCast]

lemma boxI_dist {L : ℕ} (hL : 1 ≤ L) {i : ℤ} {y : ℤ} (hy : y ∈ boxI L i) :
    |((y : ℝ) - ((i * (L : ℤ) : ℤ) : ℝ))| ≤ (L : ℝ) := by
  simp only [boxI, Finset.mem_Ico] at hy
  have h1 : (i : ℝ) * (L : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy.1
  have h2 : (y : ℝ) < (i : ℝ) * (L : ℝ) + (L : ℝ) := by
    have h2' : (y : ℝ) < ((i + 1) * (L : ℤ) : ℤ) := by exact_mod_cast hy.2
    push_cast at h2'
    nlinarith [h2']
  have hL1 : (0 : ℝ) ≤ (L : ℝ) := by positivity
  rw [abs_le]
  push_cast
  constructor <;> nlinarith

lemma boxI_nonempty {L : ℕ} (hL : 1 ≤ L) (i : ℤ) : (boxI L i).Nonempty := by
  rw [← Finset.card_pos, boxI_card hL]
  exact hL

/-- Window `(min c t, t]` as a total function of `c, t`. -/
def wCT (c t : Time) : Window := ⟨(min c t, t), min_le_right c t⟩

lemma wCT_end (c t : Time) : (wCT c t).val.2 = t := rfl

lemma wScoreR_eq_lineScore {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν θ : ℝ) (y : ℤ) (w : Window) (ω : S)
    (hn : good (N ω)) (he : exactDepth (N ω)) :
    wScoreR P N B read u ν θ y w ω =
      lineScore (N ω) (marks (B ω)) y w .output (u + θ) -
        ((w.val.2 : ℝ) - (w.val.1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ) := by
  rw [wScoreR_eq_winAffineScore (P := P) (N := N) (B := B) hread_eq u ν θ y w ω hn he]
  rfl

/-- Maximizing input site for the window score at output `y` via `scores.2`. -/
def xOf (N : S → Counts) (B : S → Bits) (read : Counts × Marks → ScoreField)
    (u θ : ℝ) (y : ℤ) (w : Window) (ω : S) : ℤ :=
  y + (readField read N B ω y w .output (u + θ)).2

lemma xOf_spec {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν θ : ℝ) (y : ℤ) (w : Window) (ω : S)
    (hn : good (N ω)) (he : exactDepth (N ω)) :
    ∃ q : ℤ, passage (N ω) (marks (B ω)) w.val.1 w.val.2 (xOf N B read u θ y w ω) y = (↑q : WithBot ℤ) ∧
      wScoreR P N B read u ν θ y w ω =
        (q : ℝ) + (u + θ) * ((xOf N B read u θ y w ω : ℝ) - (y : ℝ)) -
          ((w.val.2 : ℝ) - (w.val.1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ) := by
  have hlw := (least_winner (b := marks (B ω)) (z := y) (w := w) (side := .output)
    (u := u + θ) hn he).1
  have hsc : (readField read N B ω y w .output (u + θ)).2 =
      (scores (N ω) (marks (B ω)) y w .output (u + θ)).2 := by
    unfold readField
    rw [hread_eq (N ω) hn he]
  unfold winners at hlw
  simp only [Set.mem_ofPred_eq] at hlw
  obtain ⟨q, hch, hpay⟩ := hlw
  simp only [choices, Set.mem_ofPred_eq, EndFixed.start, EndFixed.finish] at hch
  refine ⟨q, ?_, ?_⟩
  · unfold xOf
    rw [hsc]
    simpa using hch
  · have hline : lineScore (N ω) (marks (B ω)) y w .output (u + θ) =
        (q : ℝ) + (u + θ) * (((scores (N ω) (marks (B ω)) y w .output (u + θ)).2 : ℤ) : ℝ) := by
      rw [← pay_output_sub (u + θ) _ q]
      exact hpay.symm
    rw [wScoreR_eq_lineScore hread_eq u ν θ y w ω hn he, hline]
    unfold xOf
    rw [hsc]
    push_cast
    ring

/-- Joining the maximizing witness of the piece `(t1, t2]` at `(x, y, q₁)` to a
maximizing extension leg on `(t0, t1]` at output `x` gives exact additivity of
the two centred window scores below the union window score. -/
lemma wScoreR_join_lower {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν θ : ℝ) {t0 t1 t2 : Time} (ht01 : t0 ≤ t1) (ht12 : t1 ≤ t2)
    {x y q₁ : ℤ} (ω : S) (hn : good (N ω)) (he : exactDepth (N ω))
    (hpass1 : passage (N ω) (marks (B ω)) t1 t2 x y = (↑q₁ : WithBot ℤ))
    (hval1 : wScoreR P N B read u ν θ y (⟨(t1, t2), ht12⟩ : Window) ω =
      (q₁ : ℝ) + (u + θ) * ((x : ℝ) - (y : ℝ)) -
        ((t2 : ℝ) - (t1 : ℝ)) * (velocity P N (marks ∘ B) u + ν * θ)) :
    wScoreR P N B read u ν θ y (⟨(t1, t2), ht12⟩ : Window) ω +
        wScoreR P N B read u ν θ x (⟨(t0, t1), ht01⟩ : Window) ω ≤
      wScoreR P N B read u ν θ y (⟨(t0, t2), le_trans ht01 ht12⟩ : Window) ω := by
  obtain ⟨q₀, hpass0, hval0⟩ :=
    xOf_spec (P := P) (N := N) (B := B) hread_eq u ν θ x (⟨(t0, t1), ht01⟩ : Window) ω hn he
  have hjoin := join_bound (n := N ω) (b := marks (B ω)) hn ht01 ht12
    (x := xOf N B read u θ x (⟨(t0, t1), ht01⟩ : Window) ω) (z := x) (y := y)
  rw [hpass0, hpass1, ← WithBot.coe_add] at hjoin
  have hne : passage (N ω) (marks (B ω)) t0 t2 (xOf N B read u θ x (⟨(t0, t1), ht01⟩ : Window) ω) y ≠ (⊥ : WithBot ℤ) := by
    intro hb
    rw [hb] at hjoin
    exact absurd hjoin (by simp)
  obtain ⟨qj, hqj⟩ := WithBot.ne_bot_iff_exists.mp hne
  have hqj_le : q₀ + q₁ ≤ qj := by
    rw [← hqj, WithBot.coe_le_coe] at hjoin
    exact hjoin
  have hpay := centred_pay_le_winAffineScore P N B (u := u) (ν := ν) (θ := θ)
    (y := y) (x := xOf N B read u θ x (⟨(t0, t1), ht01⟩ : Window) ω) (q := qj) (w := (⟨(t0, t2), le_trans ht01 ht12⟩ : Window)) ω hn he hqj.symm
  rw [← wScoreR_eq_winAffineScore (P := P) (N := N) (B := B) hread_eq u ν θ y _ ω hn he] at hpay
  have hqjR : ((q₀ : ℝ) + (q₁ : ℝ)) ≤ (qj : ℝ) := by exact_mod_cast hqj_le
  dsimp only at hval0 hval1 hpay ⊢
  rw [hval1, hval0]
  linarith

/-- Pure greedy first `y` in list `ys` with `R < f y`, defaulting to `ydef`. -/
def yPickL (f : ℤ → ℝ) (R : ℝ) (ydef : ℤ) : List ℤ → ℤ
  | [] => ydef
  | y :: ys => if R < f y then y else yPickL f R ydef ys

lemma yPickL_spec {f : ℤ → ℝ} {R : ℝ} {ydef : ℤ} {J : Finset ℤ} :
    ∀ (ys : List ℤ) (_hyJ : ∀ y ∈ ys, y ∈ J) (_hydef : ydef ∈ J)
      (_hex : ∃ y ∈ ys, R < f y),
      yPickL f R ydef ys ∈ J ∧ R < f (yPickL f R ydef ys) := by
  intro ys
  induction ys with
  | nil => intro _ _ hex; simp at hex
  | cons y ys ih =>
      intro hyJ hydef hex
      by_cases hy : R < f y
      · rw [yPickL, ite_eq_left hy]
        exact ⟨hyJ y (by simp), hy⟩
      · rw [yPickL, ite_eq_right hy]
        apply ih (fun z hz => hyJ z (List.mem_cons_of_mem y hz)) hydef
        obtain ⟨z, hz, hzR⟩ := hex
        have hz' : z ∈ ys := by
          rcases List.mem_cons.mp hz with h | h
          · subst z; exact (hy hzR).elim
          · exact h
        exact ⟨z, hz', hzR⟩

lemma yPickL_fiber_meas {read : Counts × Marks → ScoreField}
    (u ν θ R : ℝ) (w : Window) {a : Time} (haw : a ≤ w.val.1) :
    ∀ (ys : List ℤ) (ydef v : ℤ),
      MeasurableSet[futScoreMs (N := N) (B := B) read a]
        {ω | yPickL (fun y => wScoreR P N B read u ν θ y w ω) R ydef ys = v} := by
  intro ys
  induction ys with
  | nil =>
      intro ydef v
      have hset : {ω : S | yPickL (fun y => wScoreR P N B read u ν θ y w ω) R ydef [] = v} =
          (if ydef = v then Set.univ else ∅) := by
        ext ω
        by_cases h : ydef = v <;> simp [yPickL, h]
      rw [hset]
      by_cases h : ydef = v <;> simp [h]
  | cons y ys ih =>
      intro ydef v
      have hhigh : MeasurableSet[futScoreMs (N := N) (B := B) read a]
          {ω | R < wScoreR P N B read u ν θ y w ω} :=
        wScoreR_gt_right u ν θ y haw R
      have hset : {ω : S | yPickL (fun y => wScoreR P N B read u ν θ y w ω) R ydef (y :: ys) = v} =
          {ω | R < wScoreR P N B read u ν θ y w ω} ∩ {ω : S | y = v} ∪
          {ω | ¬ (R < wScoreR P N B read u ν θ y w ω)} ∩
            {ω : S | yPickL (fun z => wScoreR P N B read u ν θ z w ω) R ydef ys = v} := by
        ext ω
        simp only [yPickL, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases h : R < wScoreR P N B read u ν θ y w ω <;> simp [h]
      rw [hset]
      have hyset : MeasurableSet[futScoreMs (N := N) (B := B) read a] {ω : S | y = v} := by
        by_cases hyv : y = v <;> simp [hyv]
      have hm1 : MeasurableSet[futScoreMs (N := N) (B := B) read a]
          ({ω | R < wScoreR P N B read u ν θ y w ω} ∩ {ω : S | y = v}) :=
        hhigh.inter hyset
      have hm2 : MeasurableSet[futScoreMs (N := N) (B := B) read a]
          ({ω | ¬ (R < wScoreR P N B read u ν θ y w ω)} ∩
            {ω : S | yPickL (fun z => wScoreR P N B read u ν θ z w ω) R ydef ys = v}) :=
        hhigh.compl.inter (ih ydef v)
      exact hm1.union hm2

/-- Extension failure set on `(0, c]` at output `x`: window score below `-L₀`. -/
def extFail (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν θ L₀ : ℝ) (c : Time) (x : ℤ) : Set S :=
  {ω | wScoreR P N B read u ν θ x (initialWindow c) ω < -L₀}

lemma extFail_left_meas {read : Counts × Marks → ScoreField}
    (u ν θ L₀ : ℝ) (c : Time) (x : ℤ) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read c] (extFail P N B read u ν θ L₀ c x) := by
  exact wScoreR_lt_left u ν θ x (initialWindow c) (by simp [initialWindow]) (-L₀)

lemma extFail_prob_le {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hα : 0 < (α : ℝ)) (hM : MarkedClocks α P N B) (C_N hfrac : ℝ) (hd : NearbySpec.{v} C_N)
    (_hC_N : 0 < C_N) {u ν θ : ℝ} (hfrac_pos : 0 < hfrac) (hθ : |θ| ≤ hfrac)
    (hvel : ∀ θ' : ℝ, |θ'| ≤ hfrac → velocity P N (marks ∘ B) (u + θ') =
      velocity P N (marks ∘ B) u + ν * θ')
    {T D : ℝ} (hT : 1 ≤ T) (hD_eq : D = horizonScale (affineMean P N B u) T)
    (c : Time) (hcT : (c : ℝ) ≤ T) {L₀ : ℝ} (hL₀ : 0 < L₀) (x : ℤ) :
    P.real (extFail P N B read u ν θ L₀ c x) ≤ (C_N * D) / L₀ := by
  have hw_ae : (fun ω => wScoreR P N B read u ν θ x (initialWindow c) ω) =ᵐ[P]
      fun ω => winAffineScore P N B u ν θ x (initialWindow c) ω := by
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    exact wScoreR_eq_winAffineScore hread_eq u ν θ x (initialWindow c) ω hω.1 hω.2
  have hset_ae : extFail P N B read u ν θ L₀ c x =ᵐ[P]
      {ω | affineScore P N B u ν θ x c ω < -L₀} := by
    filter_upwards [hw_ae] with ω hω
    simp only [extFail, Set.mem_ofPred_eq]
    rw [hω, winAffineScore_initialWindow]
  rw [measureReal_congr hset_ae]
  have hsub : {ω | affineScore P N B u ν θ x c ω < -L₀} ⊆
      {ω | L₀ ≤ |affineScore P N B u ν θ x c ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith [neg_abs_le (affineScore P N B u ν θ x c ω)]
  obtain ⟨hint, hmean⟩ := hd α hα S P N B hM u ν hfrac hfrac_pos hvel T hT c hcT θ hθ x
  rw [← hD_eq] at hmean
  have hmark := markov_abs_real_le (P := P) hint hL₀
  have hdiv : (∫ ω, |affineScore P N B u ν θ x c ω| ∂P) / L₀ ≤ (C_N * D) / L₀ := by
    gcongr
  exact (measureReal_mono hsub).trans (hmark.trans hdiv)


/-- High window-score set on `(c, t]` at some output `y` in box `boxI L i`. -/
def testSet (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν θ R : ℝ) (L : ℕ) (c t : Time) (i : ℤ) : Set S :=
  ⋃ y ∈ boxI L i, {ω | R < wScoreR P N B read u ν θ y (wCT c t) ω}

/-- High window-score set on `(c, t]` at some integer output `y`. -/
def testAny (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν θ R : ℝ) (c t : Time) : Set S :=
  ⋃ y : ℤ, {ω | R < wScoreR P N B read u ν θ y (wCT c t) ω}

/-- First-passage stop set for box index `i` at cut `c` while scanning down from `t`:
box test holds at `c` and fails on all candidate grid cuts strictly between `c` and `t`. -/
def fstop (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν θ R : ℝ) (L : ℕ)
    (Cand : Time → Finset Time) (t : Time) (i : ℤ) (c : Time) : Set S :=
  testSet P N B read u ν θ R L c t i ∩
    (⋃ c' ∈ (Cand t).filter (fun c' => c < c'), testAny P N B read u ν θ R c' t)ᶜ

lemma mem_testSet {read : Counts × Marks → ScoreField} {u ν θ R : ℝ} {L : ℕ} {c t : Time} {i : ℤ} {ω : S} :
    ω ∈ testSet P N B read u ν θ R L c t i ↔
      ∃ y ∈ boxI L i, R < wScoreR P N B read u ν θ y (wCT c t) ω := by
  simp [testSet]

lemma mem_testAny {read : Counts × Marks → ScoreField} {u ν θ R : ℝ} {c t : Time} {ω : S} :
    ω ∈ testAny P N B read u ν θ R c t ↔
      ∃ y : ℤ, R < wScoreR P N B read u ν θ y (wCT c t) ω := by
  simp [testAny]

lemma mem_fstop {read : Counts × Marks → ScoreField} {u ν θ R : ℝ} {L : ℕ}
    {Cand : Time → Finset Time} {t c : Time} {i : ℤ} {ω : S} :
    ω ∈ fstop P N B read u ν θ R L Cand t i c ↔
      ω ∈ testSet P N B read u ν θ R L c t i ∧
      ∀ c' ∈ Cand t, c < c' → ω ∉ testAny P N B read u ν θ R c' t := by
  simp only [fstop, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter,
    not_exists]
  tauto

lemma testSet_fut_meas {read : Counts × Marks → ScoreField}
    (u ν θ R : ℝ) (L : ℕ) {c t : Time} (hc : c ≤ t) (i : ℤ) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (testSet P N B read u ν θ R L c t i) := by
  have h : ∀ y ∈ boxI L i,
      MeasurableSet[futScoreMs (N := N) (B := B) read c] {ω | R < wScoreR P N B read u ν θ y (wCT c t) ω} :=
    fun y _ => wScoreR_gt_right u ν θ y (le_min le_rfl hc) R
  exact Finset.measurableSet_biUnion _ h

lemma testAny_fut_meas {read : Counts × Marks → ScoreField}
    (u ν θ R : ℝ) {c c' t : Time} (hcc' : c ≤ c') (hc' : c' ≤ t) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (testAny P N B read u ν θ R c' t) := by
  have h : ∀ y : ℤ,
      MeasurableSet[futScoreMs (N := N) (B := B) read c] {ω | R < wScoreR P N B read u ν θ y (wCT c' t) ω} :=
    fun y => wScoreR_gt_right u ν θ y (le_min hcc' (le_trans hcc' hc')) R
  exact MeasurableSet.iUnion h

lemma testSet_past_meas {read : Counts × Marks → ScoreField}
    (u ν θ R : ℝ) (L : ℕ) {c t a : Time} (ht : t ≤ a) (i : ℤ) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read a]
      (testSet P N B read u ν θ R L c t i) := by
  have h : ∀ y ∈ boxI L i,
      MeasurableSet[pastScoreMs (N := N) (B := B) read a] {ω | R < wScoreR P N B read u ν θ y (wCT c t) ω} := by
    intro y _
    apply wScoreR_gt_left u ν θ y (wCT c t) _ R
    rw [wCT_end]
    exact ht
  exact Finset.measurableSet_biUnion _ h

lemma testAny_past_meas {read : Counts × Marks → ScoreField}
    (u ν θ R : ℝ) {c' t a : Time} (ht : t ≤ a) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read a]
      (testAny P N B read u ν θ R c' t) := by
  have h : ∀ y : ℤ,
      MeasurableSet[pastScoreMs (N := N) (B := B) read a] {ω | R < wScoreR P N B read u ν θ y (wCT c' t) ω} := by
    intro y
    apply wScoreR_gt_left u ν θ y (wCT c' t) _ R
    rw [wCT_end]
    exact ht
  exact MeasurableSet.iUnion h

lemma fstop_fut_meas {read : Counts × Marks → ScoreField}
    (u ν θ R : ℝ) (L : ℕ) (Cand : Time → Finset Time)
    {t : Time} (hCand : ∀ c ∈ Cand t, c ≤ t) {c : Time} (hc : c ∈ Cand t) (i : ℤ) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (fstop P N B read u ν θ R L Cand t i c) := by
  have hct : c ≤ t := hCand c hc
  have h1 : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (testSet P N B read u ν θ R L c t i) := testSet_fut_meas u ν θ R L hct i
  have hU : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (⋃ c' ∈ (Cand t).filter (fun c' => c < c'), testAny P N B read u ν θ R c' t) := by
    apply Finset.measurableSet_biUnion
    intro c' hc'
    have hlt : c < c' := (Finset.mem_filter.mp hc').2
    have hct' : c' ≤ t := hCand c' (Finset.mem_of_mem_filter c' hc')
    exact testAny_fut_meas u ν θ R hlt.le hct'
  have h2 : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      ((⋃ c' ∈ (Cand t).filter (fun c' => c < c'), testAny P N B read u ν θ R c' t)ᶜ) := hU.compl
  exact h1.inter h2

lemma fstop_past_meas {read : Counts × Marks → ScoreField}
    (u ν θ R : ℝ) (L : ℕ) (Cand : Time → Finset Time)
    {t : Time} (_hCand : ∀ c ∈ Cand t, c ≤ t) {c : Time} (_hc : c ∈ Cand t) (i : ℤ) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (fstop P N B read u ν θ R L Cand t i c) := by
  have h1 : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (testSet P N B read u ν θ R L c t i) := testSet_past_meas u ν θ R L (le_refl t) i
  have hU : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (⋃ c' ∈ (Cand t).filter (fun c' => c < c'), testAny P N B read u ν θ R c' t) := by
    apply Finset.measurableSet_biUnion
    intro c' _
    exact testAny_past_meas u ν θ R (le_refl t)
  have h2 : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      ((⋃ c' ∈ (Cand t).filter (fun c' => c < c'), testAny P N B read u ν θ R c' t)ᶜ) := hU.compl
  exact h1.inter h2

lemma fstop_disj {read : Counts × Marks → ScoreField}
    (u ν θ R : ℝ) (L : ℕ) (Cand : Time → Finset Time) (t : Time) (i : ℤ) :
    (↑(Cand t) : Set Time).PairwiseDisjoint (fstop P N B read u ν θ R L Cand t i) := by
  intro c1 hc1 c2 hc2 hne
  change Disjoint (fstop P N B read u ν θ R L Cand t i c1)
    (fstop P N B read u ν θ R L Cand t i c2)
  apply Set.disjoint_left.mpr
  intro ω hω1 hω2
  have h1 := mem_fstop.mp hω1
  have h2 := mem_fstop.mp hω2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnot := h1.2 c2 hc2 hlt
    apply hnot
    obtain ⟨y, _, hy⟩ := mem_testSet.mp h2.1
    exact mem_testAny.mpr ⟨y, hy⟩
  · have hnot := h2.2 c1 hc1 hgt
    apply hnot
    obtain ⟨y, _, hy⟩ := mem_testSet.mp h1.1
    exact mem_testAny.mpr ⟨y, hy⟩

/-- Greedy witness output chosen from `boxI L i` (list `toList`). -/
def yPickW (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν θ R : ℝ) (L : ℕ) (i : ℤ) (c t : Time) (ω : S) : ℤ :=
  yPickL (fun y => wScoreR P N B read u ν θ y (wCT c t) ω) R (i * (L : ℤ)) ((boxI L i).toList)

lemma ydef_mem_boxI {L : ℕ} (hL : 1 ≤ L) (i : ℤ) : i * (L : ℤ) ∈ boxI L i := by
  have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  simp only [boxI, Finset.mem_Ico]
  constructor
  · exact le_refl _
  · nlinarith

lemma yPickW_spec {read : Counts × Marks → ScoreField} {u ν θ R : ℝ} {L : ℕ}
    {i : ℤ} {c t : Time} {ω : S} (hL : 1 ≤ L) (hω : ω ∈ testSet P N B read u ν θ R L c t i) :
    yPickW P N B read u ν θ R L i c t ω ∈ boxI L i ∧
      R < wScoreR P N B read u ν θ (yPickW P N B read u ν θ R L i c t ω) (wCT c t) ω := by
  unfold yPickW
  apply yPickL_spec
  · intro y hy
    exact Finset.mem_toList.mp hy
  · exact ydef_mem_boxI hL i
  · obtain ⟨y, hyJ, hyR⟩ := mem_testSet.mp hω
    exact ⟨y, Finset.mem_toList.mpr hyJ, hyR⟩

lemma yPickW_fiber_meas {read : Counts × Marks → ScoreField}
    (u ν θ R : ℝ) (L : ℕ) {c t : Time} (hc : c ≤ t) (i : ℤ) (v : ℤ) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c] {ω | yPickW P N B read u ν θ R L i c t ω = v} :=
  yPickL_fiber_meas u ν θ R (wCT c t) (le_min le_rfl hc) ((boxI L i).toList) (i * (L : ℤ)) v

/-- Pair of chosen witness output and its maximizing input on `(c, t]`. -/
def pairX (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν θ R : ℝ) (L : ℕ) (i : ℤ) (c t : Time) (ω : S) : ℤ × ℤ :=
  (yPickW P N B read u ν θ R L i c t ω,
    xOf N B read u θ (yPickW P N B read u ν θ R L i c t ω) (wCT c t) ω)

lemma moveWindow_sub_eq {w : Window} {a : Time} (haw : a ≤ w.val.1) :
    ∃ w₀ : Window, moveWindow a w₀ = w := by
  refine ⟨(⟨(w.val.1 - a, w.val.2 - a), tsub_le_tsub_right w.property a⟩ : Window), ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact add_tsub_cancel_of_le haw
  · exact add_tsub_cancel_of_le (le_trans haw w.property)

lemma xOf_fiber_meas_right {read : Counts × Marks → ScoreField}
    (u θ : ℝ) (y : ℤ) {w : Window} {a : Time} (haw : a ≤ w.val.1) (xv : ℤ) :
    MeasurableSet[futScoreMs (N := N) (B := B) read a] {ω | xOf N B read u θ y w ω = xv} := by
  obtain ⟨w₀, hmw⟩ := moveWindow_sub_eq haw
  let g : ScoreField → ℤ := fun f => y + (f y w₀ .output (u + θ)).2
  have hg : Measurable g := by
    dsimp only [g]
    fun_prop
  have hs : MeasurableSet (g ⁻¹' {z : ℤ | z = xv}) :=
    ((Set.to_countable _).measurableSet).preimage hg
  refine (MeasurableSpace.measurableSet_comap).mpr
    ⟨g ⁻¹' {z : ℤ | z = xv}, hs, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, xOf, g, laterScores, hmw]

lemma pairX_fiber_meas {read : Counts × Marks → ScoreField}
    (u ν θ R : ℝ) (L : ℕ) {c t : Time} (hc : c ≤ t) (i : ℤ) (v : ℤ × ℤ) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c] {ω | pairX P N B read u ν θ R L i c t ω = v} := by
  have hset : {ω : S | pairX P N B read u ν θ R L i c t ω = v} =
      {ω | yPickW P N B read u ν θ R L i c t ω = v.1} ∩
      {ω | xOf N B read u θ v.1 (wCT c t) ω = v.2} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, pairX, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [← h1]
      exact h2
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h1]; exact h2⟩
  rw [hset]
  exact (yPickW_fiber_meas u ν θ R L hc i v.1).inter
    (xOf_fiber_meas_right u θ v.1 (le_min le_rfl hc) v.2)

lemma prob_param_fibres_real_le {ι : Type*} [Countable ι] {read : Counts × Marks → ScoreField}
    {a : Time} (hread : Measurable read)
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B)
    (X : S → ι) (hX : ∀ i, MeasurableSet[futScoreMs (N := N) (B := B) read a] {ω | X ω = i})
    (A : Set S) (hA : MeasurableSet[futScoreMs (N := N) (B := B) read a] A)
    (F : ι → Set S) (hF : ∀ i, MeasurableSet[pastScoreMs (N := N) (B := B) read a] (F i))
    {pF : ℝ} (hpF : 0 ≤ pF) (hFp : ∀ i, P.real (F i) ≤ pF) :
    P.real (A ∩ {ω | ω ∈ F (X ω)}) ≤ P.real A * pF := by
  have hFpEN : ∀ i, P (F i) ≤ ENNReal.ofReal pF := by
    intro i
    have h1 := hFp i
    rw [measureReal_def] at h1
    have h2 := ENNReal.ofReal_le_ofReal h1
    rwa [ENNReal.ofReal_toReal (measure_ne_top P (F i))] at h2
  have hEN := measure_param_fibres_le (P := P) hread hread_eq hM X hX A hA F hF (ENNReal.ofReal pF) hFpEN
  have hto := ENNReal.toReal_mono (show P A * ENNReal.ofReal pF ≠ ∞ by finiteness) hEN
  rw [measureReal_def, measureReal_def]
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpF] at hto

lemma wCT_eq {c t : Time} (hc : c ≤ t) : wCT c t = (⟨(c, t), hc⟩ : Window) := by
  apply Subtype.ext
  apply Prod.ext
  · exact min_eq_left hc
  · rfl

lemma wCT_zero_eq (t : Time) : wCT 0 t = initialWindow t := by
  apply Subtype.ext
  apply Prod.ext
  · exact min_eq_left bot_le
  · rfl

/-- Bad extension event at the randomly chosen pair of witness sites. -/
def pairBad (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν θ L₀ R : ℝ) (L : ℕ) (i : ℤ)
    (c t : Time) : Set S :=
  {ω | ω ∈ extFail P N B read u ν θ L₀ c (pairX P N B read u ν θ R L i c t ω).2}

lemma pairBad_meas {read : Counts × Marks → ScoreField}
    (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν θ L₀ R : ℝ) (L : ℕ) (i : ℤ) {c t : Time} (hc : c ≤ t) :
    MeasurableSet (pairBad P N B read u ν θ L₀ R L i c t) := by
  have hset : pairBad P N B read u ν θ L₀ R L i c t =
      ⋃ v : ℤ × ℤ, ({ω : S | pairX P N B read u ν θ R L i c t ω = v} ∩
        extFail P N B read u ν θ L₀ c v.2) := by
    ext ω
    simp only [pairBad, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hω
      exact ⟨_, rfl, hω⟩
    · rintro ⟨v, hXv, hFv⟩
      rw [hXv]
      exact hFv
  rw [hset]
  apply MeasurableSet.iUnion
  intro v
  exact (futScoreMs_le read hread hM c (pairX_fiber_meas u ν θ R L hc i v)).inter
    (pastScoreMs_le read hread hM c (extFail_left_meas u ν θ L₀ c v.2))

lemma pairBad_prob_le {read : Counts × Marks → ScoreField}
    (hread : Measurable read)
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hα : 0 < (α : ℝ)) (hM : MarkedClocks α P N B) (C_N hfrac : ℝ) (hd : NearbySpec.{v} C_N)
    (hC_N : 0 < C_N)
    {u ν θ : ℝ} (hfrac_pos : 0 < hfrac) (hθ : |θ| ≤ hfrac)
    (hvel : ∀ θ' : ℝ, |θ'| ≤ hfrac → velocity P N (marks ∘ B) (u + θ') =
      velocity P N (marks ∘ B) u + ν * θ')
    {T D : ℝ} (hT : 1 ≤ T) (hD_eq : D = horizonScale (affineMean P N B u) T)
    (L : ℕ) (R : ℝ) (Cand : Time → Finset Time) (i : ℤ) {c t : Time}
    (hc : c ∈ Cand t) (hCand_le : ∀ c ∈ Cand t, c ≤ t) (hcT : (c : ℝ) ≤ T)
    {L₀ : ℝ} (hL₀pos : 0 < L₀) :
    P.real (fstop P N B read u ν θ R L Cand t i c ∩ pairBad P N B read u ν θ L₀ R L i c t) ≤
      P.real (fstop P N B read u ν θ R L Cand t i c) * ((C_N * D) / L₀) := by
  have hc_le : c ≤ t := hCand_le c hc
  have hDpos : 0 < D := by
    rw [hD_eq]
    exact lt_of_lt_of_le one_pos (horizonScale_ge_one hα hM u hT)
  have hCD : 0 ≤ (C_N * D) / L₀ := div_nonneg (mul_nonneg hC_N.le hDpos.le) hL₀pos.le
  have hFpEN_real : ∀ v : ℤ × ℤ, P.real (extFail P N B read u ν θ L₀ c v.2) ≤ (C_N * D) / L₀ :=
    fun v => extFail_prob_le (P := P) hread_eq hα hM C_N hfrac hd hC_N hfrac_pos hθ hvel hT hD_eq
      c hcT hL₀pos v.2
  exact prob_param_fibres_real_le hread hread_eq hM
    (pairX P N B read u ν θ R L i c t)
    (fun v => pairX_fiber_meas u ν θ R L hc_le i v)
    (fstop P N B read u ν θ R L Cand t i c)
    (fstop_fut_meas u ν θ R L Cand hCand_le hc i)
    (fun v : ℤ × ℤ => extFail P N B read u ν θ L₀ c v.2)
    (fun v => extFail_left_meas u ν θ L₀ c v.2)
    hCD hFpEN_real

/-- One-stop bound for first-passage stop sets of a fixed box index: probability at
most `(C_b + C_N) / M` with `κ, C_b, C_thr` fixed before the model. -/
lemma one_stop_ratio {α : unitInterval} (hα : 0 < (α : ℝ)) (C_N : ℝ) (hC_N : 0 < C_N)
    (u ν h θ : ℝ) (hfrac_pos : 0 < h) (hθ : |θ| ≤ h) :
    ∃ (κ : ℕ) (C_b C_thr : ℝ), 1 ≤ κ ∧ 0 < C_b ∧ 0 < C_thr ∧
      ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → Counts) (B : S → Bits) (_hM : MarkedClocks α P N B) (_hd : NearbySpec.{v} C_N)
        (read : Counts × Marks → ScoreField) (_hread : Measurable read)
        (_hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
        (_hvel : ∀ θ' : ℝ, |θ'| ≤ h → velocity P N (marks ∘ B) (u + θ') =
          velocity P N (marks ∘ B) u + ν * θ')
        (Cand : Time → Finset Time) (t : Time) (i : ℤ)
        {M T D : ℝ} {L : ℕ}
        (_hM1 : (1 : ℝ) ≤ M) (_hT : 1 ≤ T) (_hD : 1 ≤ D)
        (_hD_eq : D = horizonScale (affineMean P N B u) T)
        (_hL : M * D ≤ (L : ℝ)) (_hLub : (L : ℝ) < M * D + 1) (_hLnat : 1 ≤ L)
        (_hCand_le : ∀ c ∈ Cand t, c ≤ t) (_htT : (t : ℝ) ≤ T)
        (_hhor : (t : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T),
          P.real (⋃ c ∈ Cand t, fstop P N B read u ν θ ((C_thr + 1) * (L : ℝ)) L Cand t i c) ≤
            (C_b + C_N) / M := by
  obtain ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, hbox⟩ :=
    box_bound_ratio.{v} hα C_N hC_N u ν h θ hfrac_pos hθ
  refine ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, ?_⟩
  intro S _ P _ N B hM hd read hread hread_eq hvel Cand t i M T D L hM1 hT hD hD_eq hL hLub hLnat
    hCand_le htT hhor
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  have hDpos : 0 < D := lt_of_lt_of_le one_pos hD
  have hLpos : (0 : ℝ) < (L : ℝ) := by nlinarith
  set R : ℝ := (C_thr + 1) * (L : ℝ) with hR_def
  set G : Set S := {ω | ∃ y ∈ boxI L i, C_thr * (L : ℝ) < wScoreR P N B read u ν θ y (initialWindow t) ω}
    with hG_def
  have hG_prob : P.real G ≤ C_b / M := by
    have hae : G =ᵐ[P] {ω | ∃ y ∈ boxI L i, C_thr * (L : ℝ) < affineScore P N B u ν θ y t ω} := by
      filter_upwards [search_event (cell_inputs hM).1] with ω hω
      change (ω ∈ G ↔ ω ∈ {ω | ∃ y ∈ boxI L i, C_thr * (L : ℝ) < affineScore P N B u ν θ y t ω})
      rw [hG_def]
      apply exists_congr
      intro y
      rw [wScoreR_eq_winAffineScore hread_eq u ν θ y (initialWindow t) ω hω.1 hω.2,
        winAffineScore_initialWindow]
    rw [measureReal_congr hae]
    have hJcard : ((boxI L i).card : ℝ) ≤ (L : ℝ) + 1 := by
      rw [boxI_card hLnat]
      linarith
    have hJdist : ∀ y ∈ boxI L i, |((y : ℝ) - ((i * (L : ℤ) : ℤ) : ℝ))| ≤ (L : ℝ) :=
      fun y hy => boxI_dist hLnat hy
    exact hbox S P N B hM hd hvel hM1 hT hD hD_eq hL hLub hJcard hJdist hhor
  have hsub : P.real (⋃ c ∈ Cand t, fstop P N B read u ν θ R L Cand t i c) ≤
      P.real (G ∪ ⋃ c ∈ Cand t, (fstop P N B read u ν θ R L Cand t i c ∩
        pairBad P N B read u ν θ (L : ℝ) R L i c t)) := by
    apply real_le_of_ae_subset P
    filter_upwards [search_event (cell_inputs hM).1] with ω hω
    intro hmem
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨c, hc, hAc⟩ := hmem
    by_cases hE : ω ∈ pairBad P N B read u ν θ (L : ℝ) R L i c t
    · apply Or.inr
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨c, hc, hAc, hE⟩
    · apply Or.inl
      have hct : c ≤ t := hCand_le c hc
      have hAc_pair := mem_fstop.mp hAc
      have hyP := yPickW_spec (P := P) (N := N) (B := B) hLnat hAc_pair.1
      have hnotlt : ¬ (wScoreR P N B read u ν θ
          (xOf N B read u θ (yPickW P N B read u ν θ R L i c t ω) (wCT c t) ω)
          (initialWindow c) ω < -(L : ℝ)) := by
        simpa only [pairBad, pairX, extFail, Set.mem_ofPred_eq] using hE
      have hExt : -(L : ℝ) ≤ wScoreR P N B read u ν θ
          (xOf N B read u θ (yPickW P N B read u ν θ R L i c t ω) (wCT c t) ω)
          (⟨(0, c), bot_le⟩ : Window) ω := le_of_not_gt hnotlt
      rw [wCT_eq hct] at hExt
      have hyR' : R < wScoreR P N B read u ν θ (yPickW P N B read u ν θ R L i c t ω)
          (⟨(c, t), hct⟩ : Window) ω := by
        rw [← wCT_eq hct]
        exact hyP.2
      have hpass_c := xOf_spec (P := P) (N := N) (B := B) hread_eq u ν θ
        (yPickW P N B read u ν θ R L i c t ω) (wCT c t) ω hω.1 hω.2
      obtain ⟨q₁, hpass1, hval1⟩ := hpass_c
      rw [wCT_eq hct] at hpass1 hval1
      dsimp only at hpass1 hval1
      have hjoin := wScoreR_join_lower (P := P) (N := N) (B := B) hread_eq u ν θ
        (t0 := (0 : Time)) (t1 := c) (t2 := t) (bot_le : (0 : Time) ≤ c) hct
        (x := xOf N B read u θ (yPickW P N B read u ν θ R L i c t ω) (⟨(c, t), hct⟩ : Window) ω)
        (y := yPickW P N B read u ν θ R L i c t ω) (q₁ := q₁) ω hω.1 hω.2 hpass1 hval1
      have hw_eq : wScoreR P N B read u ν θ (yPickW P N B read u ν θ R L i c t ω)
          (⟨(0, t), le_trans (bot_le : (0 : Time) ≤ c) hct⟩ : Window) ω =
          wScoreR P N B read u ν θ (yPickW P N B read u ν θ R L i c t ω) (initialWindow t) ω := rfl
      rw [hw_eq] at hjoin
      have hRdef : R = (C_thr + 1) * (L : ℝ) := hR_def
      show ∃ y ∈ boxI L i, C_thr * (L : ℝ) < wScoreR P N B read u ν θ y (initialWindow t) ω
      refine ⟨yPickW P N B read u ν θ R L i c t ω, hyP.1, ?_⟩
      linarith
  have hAc_meas : ∀ c ∈ Cand t, MeasurableSet (fstop P N B read u ν θ R L Cand t i c) :=
    fun c hc => futScoreMs_le read hread hM c (fstop_fut_meas u ν θ R L Cand hCand_le hc i)
  have hV_meas : ∀ c ∈ Cand t, MeasurableSet (fstop P N B read u ν θ R L Cand t i c ∩
      pairBad P N B read u ν θ (L : ℝ) R L i c t) := by
    intro c hc
    exact (hAc_meas c hc).inter (pairBad_meas hread hM u ν θ (L : ℝ) R L i (hCand_le c hc))
  have hV_le : P.real (⋃ c ∈ Cand t, (fstop P N B read u ν θ R L Cand t i c ∩
      pairBad P N B read u ν θ (L : ℝ) R L i c t)) ≤ (C_N * D) / (L : ℝ) := by
    have hpF0 : (0 : ℝ) ≤ (C_N * D) / (L : ℝ) := by positivity
    calc P.real (⋃ c ∈ Cand t, (fstop P N B read u ν θ R L Cand t i c ∩
            pairBad P N B read u ν θ (L : ℝ) R L i c t))
        ≤ ∑ c ∈ Cand t, P.real (fstop P N B read u ν θ R L Cand t i c ∩
            pairBad P N B read u ν θ (L : ℝ) R L i c t) :=
          measureReal_biUnion_finset_le (μ := P) _ _
      _ ≤ ∑ c ∈ Cand t, (P.real (fstop P N B read u ν θ R L Cand t i c) * ((C_N * D) / (L : ℝ))) := by
          apply Finset.sum_le_sum
          intro c hc
          have hc_le : c ≤ t := hCand_le c hc
          have hcc : (c : ℝ) ≤ T := by
            have h1 : (c : ℝ) ≤ (t : ℝ) := by exact_mod_cast hc_le
            linarith
          exact pairBad_prob_le (P := P) hread hread_eq hα hM C_N h hd hC_N hfrac_pos hθ hvel hT hD_eq
            L R Cand i hc hCand_le hcc hLpos
      _ = (∑ c ∈ Cand t, P.real (fstop P N B read u ν θ R L Cand t i c)) * ((C_N * D) / (L : ℝ)) := by
          rw [← Finset.sum_mul]
      _ = P.real (⋃ c ∈ Cand t, fstop P N B read u ν θ R L Cand t i c) * ((C_N * D) / (L : ℝ)) := by
          rw [measureReal_biUnion_finset (μ := P) (fstop_disj u ν θ R L Cand t i) hAc_meas]
      _ ≤ 1 * ((C_N * D) / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
      _ = (C_N * D) / (L : ℝ) := one_mul _
  have hCNL : (C_N * D) / (L : ℝ) ≤ C_N / M := by
    rw [div_le_div_iff₀ hLpos hMpos]
    have hm := mul_le_mul_of_nonneg_left hL hC_N.le
    nlinarith [hm]
  have h_union := measureReal_union_le (μ := P) G (⋃ c ∈ Cand t, (fstop P N B read u ν θ R L Cand t i c ∩
    pairBad P N B read u ν θ (L : ℝ) R L i c t))
  rw [add_div]
  linarith [hsub, h_union, hG_prob, hV_le, hCNL, hR_def]

end AffineTails
end TetrominoDeposition.Speed
