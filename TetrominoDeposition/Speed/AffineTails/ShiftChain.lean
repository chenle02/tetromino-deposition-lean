/-
Le Chen. Unit (iii) AffineTails: box-finset parameterized stop family `fstopJ`
and one-stop bound for arbitrary width-`L` boxes `J` (with card and diameter
bounds and a default point), so boxes can be shifted per window end. Same
one-stop probability ratio `(2 * C_b + C_N)/M` with common `κ, C_b, C_thr`.
-/
module

public import TetrominoDeposition.Speed.AffineTails.ShiftBox
public import TetrominoDeposition.Speed.AffineTails.MaxStopProb
public import TetrominoDeposition.Speed.AffineTails.StopB
public import TetrominoDeposition.Speed.AffineTails.TailChain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits}

def maxTestJ (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν h R : ℝ) (J : Finset ℤ) (c t : Time) : Set S :=
  {ω | R < maxScore P N B read u ν J (slopes2 h) t (c : ℝ) ω}

lemma maxTestJ_eq_biUnion {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {J : Finset ℤ}
    (hJne : J.Nonempty) (c t : Time) :
    maxTestJ P N B read u ν h R J c t =
      ⋃ y ∈ J, ⋃ θ ∈ slopes2 h, {ω : S | R < wScoreR P N B read u ν θ y (wCT c t) ω} := by
  ext ω
  constructor
  · intro hω
    have hgt : R < maxScore P N B read u ν J (slopes2 h) t (c : ℝ) ω := hω
    obtain ⟨y, hy, θ, hθ, hw⟩ := exists_wScoreR_gt_of_maxScore_gt (P := P) (read := read)
      u ν R hJne (slopes2_nonempty h) hgt
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨y, hy, θ, hθ, hw⟩
  · intro hω
    simp only [Set.mem_iUnion, exists_prop] at hω
    obtain ⟨y, hy, θ, hθ, hw⟩ := hω
    have hle := wScoreR_le_maxScore_cut (P := P) (N := N) (B := B) (read := read) (c := c) (t := t) u ν hy hθ (ω := ω)
    exact lt_of_lt_of_le hw hle

lemma mem_maxTestJ_iff {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {J : Finset ℤ}
    (hJne : J.Nonempty) (c t : Time) {ω : S} :
    ω ∈ maxTestJ P N B read u ν h R J c t ↔
      ∃ y ∈ J, ∃ θ ∈ slopes2 h, R < wScoreR P N B read u ν θ y (wCT c t) ω := by
  rw [maxTestJ_eq_biUnion hJne]
  simp

lemma maxTestJ_fut_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) {c t : Time} (hc : c ≤ t) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (maxTestJ P N B read u ν h R J c t) := by
  rw [maxTestJ_eq_biUnion hJne]
  apply Finset.measurableSet_biUnion
  intro y hy
  apply Finset.measurableSet_biUnion
  intro θ hθ
  exact wScoreR_gt_right u ν θ y (le_min le_rfl hc) R

lemma maxTestJ_past_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) {c t a : Time} (ht : t ≤ a) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read a]
      (maxTestJ P N B read u ν h R J c t) := by
  rw [maxTestJ_eq_biUnion hJne]
  apply Finset.measurableSet_biUnion
  intro y hy
  apply Finset.measurableSet_biUnion
  intro θ hθ
  apply wScoreR_gt_left u ν θ y (wCT c t) _ R
  rw [wCT_end]
  exact ht

lemma maxTestJ_amb_meas {α : unitInterval}
    {read : Counts × Marks → ScoreField} (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν h R : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) (c t : Time) :
    MeasurableSet (maxTestJ P N B read u ν h R J c t) := by
  rw [maxTestJ_eq_biUnion hJne]
  apply Finset.measurableSet_biUnion
  intro y _
  apply Finset.measurableSet_biUnion
  intro θ _
  exact measurableSet_Ioi.preimage (wScoreR_meas hread hM u ν θ y (wCT c t))

def fstopJ (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν h R : ℝ) (J : Finset ℤ)
    (Cand : Time → Finset Time) (t c : Time) : Set S :=
  maxTestJ P N B read u ν h R J c t ∩
    (⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestJ P N B read u ν h R J c' t)ᶜ

lemma mem_fstopJ {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {J : Finset ℤ}
    {Cand : Time → Finset Time} {t c : Time} {ω : S} :
    ω ∈ fstopJ P N B read u ν h R J Cand t c ↔
      ω ∈ maxTestJ P N B read u ν h R J c t ∧
      ∀ c' ∈ Cand t, c < c' → ω ∉ maxTestJ P N B read u ν h R J c' t := by
  simp only [fstopJ, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_filter,
    not_exists]
  tauto

lemma fstopJ_fut_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) (Cand : Time → Finset Time)
    {t : Time} (hCand : ∀ c ∈ Cand t, c ≤ t) {c : Time} (hc : c ∈ Cand t) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (fstopJ P N B read u ν h R J Cand t c) := by
  have h1 : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (maxTestJ P N B read u ν h R J c t) :=
    maxTestJ_fut_meas u ν h R J hJne (hCand c hc)
  have hU : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      (⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestJ P N B read u ν h R J c' t) := by
    apply Finset.measurableSet_biUnion
    intro c' hc'
    have hlt : c < c' := (Finset.mem_filter.mp hc').2
    have hct' : c' ≤ t := hCand c' (Finset.mem_of_mem_filter c' hc')
    rw [maxTestJ_eq_biUnion hJne]
    apply Finset.measurableSet_biUnion
    intro y hy
    apply Finset.measurableSet_biUnion
    intro θ hθ
    exact wScoreR_gt_right u ν θ y (le_min hlt.le (le_trans hlt.le hct')) R
  have h2 : MeasurableSet[futScoreMs (N := N) (B := B) read c]
      ((⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestJ P N B read u ν h R J c' t)ᶜ) := hU.compl
  exact h1.inter h2

lemma fstopJ_past_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) (Cand : Time → Finset Time)
    {t : Time} (_hCand : ∀ c ∈ Cand t, c ≤ t) {c : Time} (_hc : c ∈ Cand t) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (fstopJ P N B read u ν h R J Cand t c) := by
  have h1 : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (maxTestJ P N B read u ν h R J c t) :=
    maxTestJ_past_meas u ν h R J hJne (le_refl t)
  have hU : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestJ P N B read u ν h R J c' t) := by
    apply Finset.measurableSet_biUnion
    intro c' _
    rw [maxTestJ_eq_biUnion hJne]
    apply Finset.measurableSet_biUnion
    intro y hy
    apply Finset.measurableSet_biUnion
    intro θ hθ
    apply wScoreR_gt_left u ν θ y (wCT c' t) _ R
    rw [wCT_end]
  have h2 : MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      ((⋃ c' ∈ (Cand t).filter (fun c' => c < c'), maxTestJ P N B read u ν h R J c' t)ᶜ) := hU.compl
  exact h1.inter h2

lemma fstopJ_disj {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (J : Finset ℤ) (Cand : Time → Finset Time) (t : Time) :
    (↑(Cand t) : Set Time).PairwiseDisjoint (fstopJ P N B read u ν h R J Cand t) := by
  intro c1 hc1 c2 hc2 hne
  change Disjoint (fstopJ P N B read u ν h R J Cand t c1)
    (fstopJ P N B read u ν h R J Cand t c2)
  apply Set.disjoint_left.mpr
  intro ω hω1 hω2
  have h1 := (mem_fstopJ (P := P) (read := read)).mp hω1
  have h2 := (mem_fstopJ (P := P) (read := read)).mp hω2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (h1.2 c2 hc2 hlt) h2.1
  · exact (h2.2 c1 hc1 hgt) h1.1

lemma fstopJ_amb_meas {α : unitInterval}
    {read : Counts × Marks → ScoreField} (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν h R : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) (Cand : Time → Finset Time) (t c : Time) :
    MeasurableSet (fstopJ P N B read u ν h R J Cand t c) := by
  apply MeasurableSet.inter (maxTestJ_amb_meas hread hM u ν h R J hJne c t)
  apply MeasurableSet.compl
  apply Finset.measurableSet_biUnion
  intro c' _
  exact maxTestJ_amb_meas hread hM u ν h R J hJne c' t

def pairDefJ (ydef : ℤ) (h : ℝ) : ℤ × ↥(slopes2 h) :=
  (ydef, ⟨-h, mem_slopes2.mpr (Or.inl rfl)⟩)

def pairSubListJ (J : Finset ℤ) (h : ℝ) : List (ℤ × ↥(slopes2 h)) :=
  (J.toList.map (fun y => (y, (⟨-h, mem_slopes2.mpr (Or.inl rfl)⟩ : ↥(slopes2 h))))) ++
  (J.toList.map (fun y => (y, (⟨h, mem_slopes2.mpr (Or.inr rfl)⟩ : ↥(slopes2 h)))))

lemma pairSubListJ_mem_pred (J : Finset ℤ) (h : ℝ) :
    ∀ a ∈ pairSubListJ J h, a.1 ∈ J := by
  intro a ha
  simp only [pairSubListJ, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨b, hb, heq⟩ | ⟨b, hb, heq⟩
  · rw [← heq]; exact Finset.mem_toList.mp hb
  · rw [← heq]; exact Finset.mem_toList.mp hb

lemma pairSubListJ_hex_of_maxTest {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {J : Finset ℤ} {c t : Time} {ω : S}
    (hJne : J.Nonempty) (hω : ω ∈ maxTestJ P N B read u ν h R J c t) :
    ∃ a ∈ pairSubListJ J h, R < pairScore P N B read u ν c t a ω := by
  have hm := (mem_maxTestJ_iff (P := P) (read := read) hJne c t).mp hω
  obtain ⟨y, hy, θ, hθ, hw⟩ := hm
  rw [mem_slopes2] at hθ
  rcases hθ with hθ' | hθ'
  · subst θ
    refine ⟨(y, ⟨-h, mem_slopes2.mpr (Or.inl rfl)⟩), ?_, hw⟩
    simp only [pairSubListJ, List.mem_append, List.mem_map]
    exact Or.inl ⟨y, Finset.mem_toList.mpr hy, rfl⟩
  · subst θ
    refine ⟨(y, ⟨h, mem_slopes2.mpr (Or.inr rfl)⟩), ?_, hw⟩
    simp only [pairSubListJ, List.mem_append, List.mem_map]
    exact Or.inr ⟨y, Finset.mem_toList.mpr hy, rfl⟩

def pairPickJ (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν h R : ℝ) (ydef : ℤ) (J : Finset ℤ) (c t : Time) (ω : S) :
    ℤ × ↥(slopes2 h) :=
  pickL (fun a : ℤ × ↥(slopes2 h) => pairScore P N B read u ν c t a ω) R
    (pairDefJ ydef h) (pairSubListJ J h)

lemma pairPickJ_mem {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {J : Finset ℤ} {ydef : ℤ} {c t : Time} {ω : S}
    (hydef : ydef ∈ J) (hJne : J.Nonempty) (hω : ω ∈ maxTestJ P N B read u ν h R J c t) :
    (pairPickJ P N B read u ν h R ydef J c t ω).1 ∈ J ∧
      R < pairScore P N B read u ν c t (pairPickJ P N B read u ν h R ydef J c t ω) ω := by
  unfold pairPickJ
  refine pickL_spec (Pmem := fun a : ℤ × ↥(slopes2 h) => a.1 ∈ J)
    (pairSubListJ J h) (pairSubListJ_mem_pred J h) hydef ?_
  exact pairSubListJ_hex_of_maxTest hJne hω

lemma pairPickJ_fiber_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (ydef : ℤ) (J : Finset ℤ) {c t : Time} (hc : c ≤ t)
    (v : ℤ × ↥(slopes2 h)) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      {ω | pairPickJ P N B read u ν h R ydef J c t ω = v} := by
  apply pickL_fiber_meas (a_cut := c) (adef := pairDefJ ydef h) (l := pairSubListJ J h)
  intro a
  exact wScoreR_gt_right (P := P) (N := N) (B := B) (read := read) u ν a.2.val a.1 (le_min le_rfl hc) R

def tripleXJ (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν h R : ℝ) (J : Finset ℤ) (ydef : ℤ) (c t : Time) (ω : S) :
    (ℤ × ↥(slopes2 h)) × ℤ :=
  (pairPickJ P N B read u ν h R ydef J c t ω,
    xOf N B read u (pairPickJ P N B read u ν h R ydef J c t ω).2.val
      (pairPickJ P N B read u ν h R ydef J c t ω).1 (wCT c t) ω)

lemma tripleXJ_fiber_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (J : Finset ℤ) (ydef : ℤ) {c t : Time} (hc : c ≤ t)
    (v : (ℤ × ↥(slopes2 h)) × ℤ) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      {ω | tripleXJ P N B read u ν h R J ydef c t ω = v} := by
  obtain ⟨va, vx⟩ := v
  have hset : {ω : S | tripleXJ P N B read u ν h R J ydef c t ω = (va, vx)} =
      {ω | pairPickJ P N B read u ν h R ydef J c t ω = va} ∩
      {ω | xOf N B read u va.2.val va.1 (wCT c t) ω = vx} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, tripleXJ]
    constructor
    · intro hmem
      have h1 : pairPickJ P N B read u ν h R ydef J c t ω = va := congrArg Prod.fst hmem
      have h2 : xOf N B read u (pairPickJ P N B read u ν h R ydef J c t ω).2.val
          (pairPickJ P N B read u ν h R ydef J c t ω).1 (wCT c t) ω = vx := congrArg Prod.snd hmem
      rw [h1] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      apply Prod.ext h1
      rw [h1]
      exact h2
  rw [hset]
  exact (pairPickJ_fiber_meas (read := read) u ν h R ydef J hc va).inter
    (xOf_fiber_meas_right (N := N) (B := B) (read := read) u va.2.val va.1 (le_min le_rfl hc) vx)

def pairBadMJ (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν L₀ h R : ℝ) (J : Finset ℤ) (ydef : ℤ)
    (c t : Time) : Set S :=
  {ω | ω ∈ extFail P N B read u ν ((tripleXJ P N B read u ν h R J ydef c t ω).1.2.val) L₀ c
      (tripleXJ P N B read u ν h R J ydef c t ω).2}

lemma pairBadMJ_amb_meas {α : unitInterval} {read : Counts × Marks → ScoreField}
    (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν L₀ h R : ℝ) (J : Finset ℤ) (ydef : ℤ) {c t : Time} (hc : c ≤ t) :
    MeasurableSet (pairBadMJ P N B read u ν L₀ h R J ydef c t) := by
  have hset : pairBadMJ P N B read u ν L₀ h R J ydef c t =
      ⋃ v : (ℤ × ↥(slopes2 h)) × ℤ,
        ({ω : S | tripleXJ P N B read u ν h R J ydef c t ω = v} ∩
          extFail P N B read u ν v.1.2.val L₀ c v.2) := by
    ext ω
    simp only [pairBadMJ, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hω
      exact ⟨_, rfl, hω⟩
    · rintro ⟨v, hXv, hFv⟩
      rw [hXv]
      exact hFv
  rw [hset]
  apply MeasurableSet.iUnion
  intro v
  exact (futScoreMs_le read hread hM c (tripleXJ_fiber_meas u ν h R J ydef hc v)).inter
    (pastScoreMs_le read hread hM c (extFail_left_meas u ν v.1.2.val L₀ c v.2))

lemma pairBadMJ_prob_le {α : unitInterval} {read : Counts × Marks → ScoreField}
    (hread : Measurable read)
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hα : 0 < (α : ℝ)) (hM : MarkedClocks α P N B) (C_N h : ℝ) (hd : NearbySpec.{v} C_N)
    (hC_N : 0 < C_N) (hfrac_pos : 0 < h)
    (hvel : ∀ θ' : ℝ, |θ'| ≤ h → velocity P N (marks ∘ B) (u + θ') =
      velocity P N (marks ∘ B) u + ν * θ')
    {T D : ℝ} (hT : 1 ≤ T) (hD_eq : D = horizonScale (affineMean P N B u) T)
    (R : ℝ) (J : Finset ℤ) (ydef : ℤ) (hJne : J.Nonempty) (Cand : Time → Finset Time) {c t : Time}
    (hc : c ∈ Cand t) (hCand_le : ∀ c ∈ Cand t, c ≤ t) (hcT : (c : ℝ) ≤ T)
    {L₀ : ℝ} (hL₀pos : 0 < L₀) :
    P.real (fstopJ P N B read u ν h R J Cand t c ∩ pairBadMJ P N B read u ν L₀ h R J ydef c t) ≤
      P.real (fstopJ P N B read u ν h R J Cand t c) * ((C_N * D) / L₀) := by
  have hc_le : c ≤ t := hCand_le c hc
  have hDpos : 0 < D := by
    rw [hD_eq]
    exact lt_of_lt_of_le one_pos (horizonScale_ge_one hα hM u hT)
  have hCD : 0 ≤ (C_N * D) / L₀ := div_nonneg (mul_nonneg hC_N.le hDpos.le) hL₀pos.le
  have hFp : ∀ v : (ℤ × ↥(slopes2 h)) × ℤ,
      P.real (extFail P N B read u ν v.1.2.val L₀ c v.2) ≤ (C_N * D) / L₀ :=
    fun v => extFail_prob_le (P := P) (N := N) (B := B) (θ := v.1.2.val) hread_eq hα hM C_N h hd hC_N
      hfrac_pos (slopes2_abs_le hfrac_pos v.1.2.property) hvel hT hD_eq c hcT hL₀pos v.2
  unfold pairBadMJ
  exact prob_param_fibres_real_le (P := P) hread hread_eq hM
    (tripleXJ P N B read u ν h R J ydef c t)
    (fun v => tripleXJ_fiber_meas (P := P) (N := N) (B := B) (read := read) u ν h R J ydef hc_le v)
    (fstopJ P N B read u ν h R J Cand t c)
    (fstopJ_fut_meas (P := P) (N := N) (B := B) (read := read) u ν h R J hJne Cand
      (fun c hc => hCand_le c hc) hc)
    (fun v : (ℤ × ↥(slopes2 h)) × ℤ => extFail P N B read u ν v.1.2.val L₀ c v.2)
    (fun v => extFail_left_meas (P := P) (N := N) (B := B) (read := read) u ν v.1.2.val L₀ c v.2)
    hCD hFp

lemma one_stop_max_ratioJ {α : unitInterval} (hα : 0 < (α : ℝ))
    (C_N : ℝ) (hC_N : 0 < C_N) (u ν h : ℝ) (hfrac_pos : 0 < h) :
    ∃ (κ : ℕ) (C_b C_thr : ℝ), 1 ≤ κ ∧ 0 < C_b ∧ 0 < C_thr ∧
      ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → Counts) (B : S → Bits) (_hM : MarkedClocks α P N B) (_hd : NearbySpec.{v} C_N)
        (read : Counts × Marks → ScoreField) (_hread : Measurable read)
        (_hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
        (_hvel : ∀ θ' : ℝ, |θ'| ≤ h → velocity P N (marks ∘ B) (u + θ') =
          velocity P N (marks ∘ B) u + ν * θ')
        (Cand : Time → Finset Time) (t : Time)
        {M T D : ℝ} {L : ℕ}
        (_hM1 : (1 : ℝ) ≤ M) (_hT : 1 ≤ T) (_hD : 1 ≤ D)
        (_hD_eq : D = horizonScale (affineMean P N B u) T)
        (_hL : M * D ≤ (L : ℝ)) (_hLub : (L : ℝ) < M * D + 1) (_hLnat : 1 ≤ L)
        (_hCand_le : ∀ c ∈ Cand t, c ≤ t) (_htT : (t : ℝ) ≤ T)
        (_hhor : (t : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T)
        (J : Finset ℤ) (yc ydef : ℤ) (_hBcard : (J.card : ℝ) ≤ (L : ℝ) + 1)
        (_hBdist : ∀ y ∈ J, |((y : ℝ)) - ((yc : ℝ))| ≤ (L : ℝ)) (_hydef : ydef ∈ J),
          P.real (⋃ c ∈ Cand t, fstopJ P N B read u ν h ((C_thr + 1) * (L : ℝ)) J Cand t c) ≤
            (2 * C_b + C_N) / M := by
  have hθn : |-h| ≤ h := by rw [abs_neg, abs_of_pos hfrac_pos]
  have hθp : |h| ≤ h := (abs_of_pos hfrac_pos).le
  obtain ⟨KA, CbA, CthA, hKA, hCbA, hCthA, hboxA⟩ :=
    box_bound_ratio.{v} hα C_N hC_N u ν h (-h) hfrac_pos hθn
  obtain ⟨KB, CbB, CthB, hKB, hCbB, hCthB, hboxB⟩ :=
    box_bound_ratio.{v} hα C_N hC_N u ν h h hfrac_pos hθp
  refine ⟨max KA KB, (max CbA CbB), (max CthA CthB), ?_, ?_, ?_, ?_⟩
  · exact le_trans hKA (Nat.le_max_left _ _)
  · exact lt_of_lt_of_le hCbA (le_max_left _ _)
  · exact lt_of_lt_of_le hCthA (le_max_left _ _)
  · intro S _ P _ N B hM hd read hread hread_eq hvel Cand t M T D L hM1 hT hD hD_eq hL hLub hLnat
      hCand_le htT hhor J yc ydef hBcard hBdist hydef
    have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
    have hDpos : 0 < D := lt_of_lt_of_le one_pos hD
    have hLpos : (0 : ℝ) < (L : ℝ) := by nlinarith
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := hLpos.le
    have hR_def : (((max CthA CthB) + 1) * (L : ℝ)) - (L : ℝ) = (max CthA CthB) * (L : ℝ) := by ring
    have hJne : J.Nonempty := ⟨ydef, hydef⟩
    have hGθ_prob : ∀ θ ∈ slopes2 h,
        P.real {ω : S | ∃ y ∈ J, (max CthA CthB) * (L : ℝ) <
          wScoreR P N B read u ν θ y (initialWindow t) ω} ≤ (max CbA CbB) / M := by
      intro θ hθmem
      rw [mem_slopes2] at hθmem
      rcases hθmem with hθ' | hθ'
      · subst θ
        have hhor1 : (t : ℝ) + (KA : ℝ) * (L : ℝ) ≤ 2 * T := by
          have hk : (KA : ℝ) ≤ ((max KA KB : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_left KA KB
          nlinarith [mul_le_mul_of_nonneg_right hk hL0]
        have h1 := hboxA S P N B hM hd hvel hM1 hT hD hD_eq hL hLub hBcard hBdist hhor1
        have hsub : {ω : S | ∃ y ∈ J, (max CthA CthB) * (L : ℝ) < affineScore P N B u ν (-h) y t ω} ⊆
            {ω : S | ∃ y ∈ J, CthA * (L : ℝ) < affineScore P N B u ν (-h) y t ω} := by
          rintro ω ⟨y, hy, hyR⟩
          have hmul : CthA * (L : ℝ) ≤ (max CthA CthB) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left CthA CthB) hL0
          exact ⟨y, hy, lt_of_le_of_lt hmul hyR⟩
        have h2 := (measureReal_mono hsub).trans h1
        have h3 : CbA / M ≤ (max CbA CbB) / M := by
          gcongr
          exact le_max_left _ _
        have hbase : P.real {ω : S | ∃ y ∈ J, (max CthA CthB) * (L : ℝ) <
            affineScore P N B u ν (-h) y t ω} ≤ (max CbA CbB) / M := le_trans h2 h3
        have hae : {ω : S | ∃ y ∈ J, (max CthA CthB) * (L : ℝ) <
            wScoreR P N B read u ν (-h) y (initialWindow t) ω} =ᵐ[P]
            {ω : S | ∃ y ∈ J, (max CthA CthB) * (L : ℝ) < affineScore P N B u ν (-h) y t ω} := by
          filter_upwards [search_event (cell_inputs hM).1] with ω hω
          apply exists_congr
          intro y
          apply and_congr_right
          intro _
          rw [wScoreR_eq_winAffineScore hread_eq u ν (-h) y (initialWindow t) ω hω.1 hω.2,
            winAffineScore_initialWindow]
        rw [measureReal_congr hae]
        exact hbase
      · subst θ
        have hhor2 : (t : ℝ) + (KB : ℝ) * (L : ℝ) ≤ 2 * T := by
          have hk : (KB : ℝ) ≤ ((max KA KB : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_right KA KB
          nlinarith [mul_le_mul_of_nonneg_right hk hL0]
        have h1 := hboxB S P N B hM hd hvel hM1 hT hD hD_eq hL hLub hBcard hBdist hhor2
        have hsub : {ω : S | ∃ y ∈ J, (max CthA CthB) * (L : ℝ) < affineScore P N B u ν h y t ω} ⊆
            {ω : S | ∃ y ∈ J, CthB * (L : ℝ) < affineScore P N B u ν h y t ω} := by
          rintro ω ⟨y, hy, hyR⟩
          have hmul : CthB * (L : ℝ) ≤ (max CthA CthB) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right CthA CthB) hL0
          exact ⟨y, hy, lt_of_le_of_lt hmul hyR⟩
        have h2 := (measureReal_mono hsub).trans h1
        have h3 : CbB / M ≤ (max CbA CbB) / M := by
          gcongr
          exact le_max_right _ _
        have hbase : P.real {ω : S | ∃ y ∈ J, (max CthA CthB) * (L : ℝ) <
            affineScore P N B u ν h y t ω} ≤ (max CbA CbB) / M := le_trans h2 h3
        have hae : {ω : S | ∃ y ∈ J, (max CthA CthB) * (L : ℝ) <
            wScoreR P N B read u ν h y (initialWindow t) ω} =ᵐ[P]
            {ω : S | ∃ y ∈ J, (max CthA CthB) * (L : ℝ) < affineScore P N B u ν h y t ω} := by
          filter_upwards [search_event (cell_inputs hM).1] with ω hω
          apply exists_congr
          intro y
          apply and_congr_right
          intro _
          rw [wScoreR_eq_winAffineScore hread_eq u ν h y (initialWindow t) ω hω.1 hω.2,
            winAffineScore_initialWindow]
        rw [measureReal_congr hae]
        exact hbase
    set G : Set S := ⋃ θ ∈ slopes2 h, {ω : S | ∃ y ∈ J, (max CthA CthB) * (L : ℝ) <
      wScoreR P N B read u ν θ y (initialWindow t) ω} with hG_def
    have hG_prob : P.real G ≤ 2 * ((max CbA CbB) / M) := by
      rw [hG_def]
      have hsum := measureReal_biUnion_finset_le (μ := P) (slopes2 h)
        (fun θ : ℝ => {ω : S | ∃ y ∈ J, (max CthA CthB) * (L : ℝ) <
          wScoreR P N B read u ν θ y (initialWindow t) ω})
      have hcard : ((slopes2 h).card : ℝ) ≤ 2 := by
        have hc_nat : (slopes2 h).card ≤ 2 := by
          have h1 : (slopes2 h).card ≤ ({h} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
          rw [Finset.card_singleton] at h1
          exact h1
        exact_mod_cast hc_nat
      have hsum_le : ∑ θ ∈ slopes2 h, P.real ({ω : S | ∃ y ∈ J, (max CthA CthB) * (L : ℝ) <
          wScoreR P N B read u ν θ y (initialWindow t) ω}) ≤ ∑ θ ∈ slopes2 h, ((max CbA CbB) / M) :=
        Finset.sum_le_sum (fun θ hθ => hGθ_prob θ hθ)
      have hsum_const : (∑ θ ∈ slopes2 h, ((max CbA CbB) / M)) = ((slopes2 h).card : ℝ) * ((max CbA CbB) / M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hlast : ((slopes2 h).card : ℝ) * ((max CbA CbB) / M) ≤ 2 * ((max CbA CbB) / M) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      linarith
    have hsub : P.real (⋃ c ∈ Cand t, fstopJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) J Cand t c) ≤
        P.real (G ∪ ⋃ c ∈ Cand t, (fstopJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) J Cand t c ∩
          pairBadMJ P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) J ydef c t)) := by
      apply real_le_of_ae_subset P
      filter_upwards [search_event (cell_inputs hM).1] with ω hω hmem
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨c, hc, hAc⟩ := hmem
      by_cases hE : ω ∈ pairBadMJ P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) J ydef c t
      · apply Or.inr
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨c, hc, hAc, hE⟩
      · apply Or.inl
        have hct : c ≤ t := hCand_le c hc
        have hAc_pair := (mem_fstopJ (P := P) (read := read)).mp hAc
        have hyP := pairPickJ_mem (P := P) (read := read) (u := u) (ν := ν) (h := h) (R := (((max CthA CthB) + 1) * (L : ℝ))) hydef hJne hAc_pair.1
        have hExt : -((L : ℝ)) ≤ wScoreR P N B read u ν ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).2.val) (xOf N B read u ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).2.val) ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).1) (wCT c t) ω) (initialWindow c) ω := by
          apply not_lt.mp
          simpa only [pairBadMJ, tripleXJ, extFail, Set.mem_ofPred_eq] using hE
        have hhyR : ((((max CthA CthB) + 1) * (L : ℝ))) < wScoreR P N B read u ν ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).2.val) ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).1) (⟨(c, t), hct⟩ : Window) ω := by
          rw [← wCT_eq hct]
          have h2 := hyP.2
          dsimp only [pairScore] at h2
          exact h2
        obtain ⟨q₁, hpass1, hval1⟩ := xOf_spec (P := P) (N := N) (B := B) hread_eq u ν ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).2.val) ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).1) (wCT c t) ω hω.1 hω.2
        rw [wCT_eq hct] at hpass1 hval1 hExt
        dsimp only at hpass1 hval1 hExt
        rw [show initialWindow c = (⟨(0, c), bot_le⟩ : Window) from rfl] at hExt
        have hjoin := wScoreR_join_lower (P := P) (N := N) (B := B) hread_eq u ν ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).2.val)
          (t0 := (0 : Time)) (t1 := c) (t2 := t) (bot_le : (0 : Time) ≤ c) hct
          (x := (xOf N B read u ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).2.val) ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).1) (⟨(c, t), hct⟩ : Window) ω)) (y := ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).1)) (q₁ := q₁) ω hω.1 hω.2 hpass1 hval1
        have hw_eq : wScoreR P N B read u ν ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).2.val) ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).1) (⟨(0, t), le_trans (bot_le : (0 : Time) ≤ c) hct⟩ : Window) ω =
            wScoreR P N B read u ν ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).2.val) ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).1) (initialWindow t) ω := rfl
        rw [hw_eq] at hjoin
        have hθmem : ((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).2.val) ∈ slopes2 h := (pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).2.property
        rw [hG_def]
        apply Set.mem_iUnion.mpr
        refine ⟨((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).2.val), ?_⟩
        apply Set.mem_iUnion.mpr
        refine ⟨hθmem, ?_⟩
        refine ⟨((pairPickJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) ydef J c t ω).1), hyP.1, ?_⟩
        linarith
    have hAc_meas : ∀ c ∈ Cand t, MeasurableSet (fstopJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) J Cand t c) := by
      intro c hc
      have hF := fstopJ_fut_meas (P := P) (N := N) (B := B) (read := read) u ν h (((max CthA CthB) + 1) * (L : ℝ)) J hJne Cand
        (fun c hc => hCand_le c hc) hc
      exact futScoreMs_le read hread hM c hF
    have hV_le : P.real (⋃ c ∈ Cand t, (fstopJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) J Cand t c ∩
        pairBadMJ P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) J ydef c t)) ≤ (C_N * D) / (L : ℝ) := by
      have hpF0 : (0 : ℝ) ≤ (C_N * D) / (L : ℝ) := by positivity
      calc P.real (⋃ c ∈ Cand t, (fstopJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) J Cand t c ∩
              pairBadMJ P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) J ydef c t))
          ≤ ∑ c ∈ Cand t, P.real (fstopJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) J Cand t c ∩
              pairBadMJ P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) J ydef c t) :=
            measureReal_biUnion_finset_le (μ := P) _ _
        _ ≤ ∑ c ∈ Cand t, (P.real (fstopJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) J Cand t c) * ((C_N * D) / (L : ℝ))) := by
            apply Finset.sum_le_sum
            intro c hc
            have hc_le : c ≤ t := hCand_le c hc
            have hcc : (c : ℝ) ≤ T := by
              have h1 : (c : ℝ) ≤ (t : ℝ) := by exact_mod_cast hc_le
              linarith
            exact pairBadMJ_prob_le hread hread_eq hα hM C_N h hd hC_N hfrac_pos hvel hT hD_eq
              (((max CthA CthB) + 1) * (L : ℝ)) J ydef hJne Cand hc hCand_le hcc hLpos
        _ = (∑ c ∈ Cand t, P.real (fstopJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) J Cand t c)) * ((C_N * D) / (L : ℝ)) := by
            rw [← Finset.sum_mul]
        _ = P.real (⋃ c ∈ Cand t, fstopJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) J Cand t c) * ((C_N * D) / (L : ℝ)) := by
            rw [measureReal_biUnion_finset (μ := P) (fstopJ_disj u ν h (((max CthA CthB) + 1) * (L : ℝ)) J Cand t) hAc_meas]
        _ ≤ 1 * ((C_N * D) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
        _ = (C_N * D) / (L : ℝ) := one_mul _
    have hCNL : (C_N * D) / (L : ℝ) ≤ C_N / M := by
      rw [div_le_div_iff₀ hLpos hMpos]
      have hm := mul_le_mul_of_nonneg_left hL hC_N.le
      nlinarith [hm]
    have h_union := measureReal_union_le (μ := P) G (⋃ c ∈ Cand t, (fstopJ P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) J Cand t c ∩
      pairBadMJ P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) J ydef c t))
    have hdiv2 : (2 * (max CbA CbB) + C_N) / M = 2 * ((max CbA CbB) / M) + C_N / M := by
      rw [add_div]
      ring
    rw [hdiv2]
    linarith

/-- Terminal non-stop set on box finset `J`. -/
def endNonStopJ (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν h R : ℝ) (J : Finset ℤ)
    (Cand : Time → Finset Time) (t : Time) : Set S :=
  (⋃ q ∈ Cand t, maxTestJ P N B read u ν h R J q t)ᶜ

lemma mem_endNonStopJ {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {J : Finset ℤ}
    {Cand : Time → Finset Time} {t : Time} {ω : S} :
    ω ∈ endNonStopJ P N B read u ν h R J Cand t ↔
      ∀ q ∈ Cand t, ω ∉ maxTestJ P N B read u ν h R J q t := by
  simp only [endNonStopJ, Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
  constructor
  · intro h q hq hm
    exact h ⟨q, hq, hm⟩
  · intro h hbig
    obtain ⟨q, hq, hm⟩ := hbig
    exact h q hq hm

lemma endNonStopJ_past_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) (Cand : Time → Finset Time) (t : Time) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (endNonStopJ P N B read u ν h R J Cand t) := by
  apply MeasurableSet.compl
  apply Finset.measurableSet_biUnion
  intro q _
  exact maxTestJ_past_meas u ν h R J hJne (le_refl t)

lemma endNonStopJ_amb_meas {α : unitInterval}
    {read : Counts × Marks → ScoreField} (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν h R : ℝ) (J : Finset ℤ) (hJne : J.Nonempty) (Cand : Time → Finset Time) (t : Time) :
    MeasurableSet (endNonStopJ P N B read u ν h R J Cand t) := by
  apply MeasurableSet.compl
  apply Finset.measurableSet_biUnion
  intro q _
  exact maxTestJ_amb_meas hread hM u ν h R J hJne q t

/-- Either terminal non-stop holds on box `J`, or a `fstopJ` cut exists. -/
lemma endNonStopJ_or_fstopJ {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (J : Finset ℤ) (Cand : Time → Finset Time) (t : Time) (ω : S) :
    ω ∈ endNonStopJ P N B read u ν h R J Cand t ∨
      ∃ c ∈ Cand t, ω ∈ fstopJ P N B read u ν h R J Cand t c := by
  classical
  by_cases hex : ∃ q ∈ Cand t, ω ∈ maxTestJ P N B read u ν h R J q t
  · apply Or.inr
    have hSne : ((Cand t).filter (fun q => ω ∈ maxTestJ P N B read u ν h R J q t)).Nonempty := by
      obtain ⟨q, hq, hmax⟩ := hex
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hmax⟩⟩
    have hcmax_mem := Finset.max'_mem _ hSne
    have hcmax_pair := Finset.mem_filter.mp hcmax_mem
    refine ⟨(Cand t).filter (fun q => ω ∈ maxTestJ P N B read u ν h R J q t) |>.max' hSne, hcmax_pair.1,
      (mem_fstopJ (P := P) (read := read)).mpr ⟨hcmax_pair.2, ?_⟩⟩
    intro c' hc' hlt hmem
    have hc'high : c' ∈ (Cand t).filter (fun q => ω ∈ maxTestJ P N B read u ν h R J q t) :=
      Finset.mem_filter.mpr ⟨hc', hmem⟩
    have hle := Finset.le_max' _ c' hc'high
    exact (lt_irrefl _ (lt_of_le_of_lt hle hlt))
  · apply Or.inl
    apply (mem_endNonStopJ (P := P) (read := read)).mpr
    intro q hq hmem
    exact hex ⟨q, hq, hmem⟩

lemma maxScore_le_of_endNonStopJ_at {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {J : Finset ℤ}
    {Cand : Time → Finset Time} {t q : Time} {ω : S}
    (hE : ω ∈ endNonStopJ P N B read u ν h R J Cand t) (hq : q ∈ Cand t) :
    maxScore P N B read u ν J (slopes2 h) t (q : ℝ) ω ≤ R := by
  have hnot := (mem_endNonStopJ (P := P) (read := read)).mp hE q hq
  exact not_lt.mp hnot

/-- Probability bound for `tailChain` with shifted/family boxes `BoxAt`. -/
lemma tailChainJ_real_le {α : unitInterval} (hα : 0 < (α : ℝ))
    (C_N : ℝ) (hC_N : 0 < C_N) (u ν h : ℝ) (hfrac_pos : 0 < h) :
    ∃ (κ : ℕ) (C_b C_thr : ℝ), 1 ≤ κ ∧ 0 < C_b ∧ 0 < C_thr ∧
      ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → Counts) (B : S → Bits) (_hM : MarkedClocks α P N B) (_hd : NearbySpec.{v} C_N)
        (read : Counts × Marks → ScoreField) (_hread : Measurable read)
        (_hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
        (_hvel : ∀ θ' : ℝ, |θ'| ≤ h → velocity P N (marks ∘ B) (u + θ') =
          velocity P N (marks ∘ B) u + ν * θ')
        {M T D : ℝ} {L : ℕ}
        (_hM1 : (1 : ℝ) ≤ M) (_hT : 1 ≤ T) (_hD : 1 ≤ D)
        (_hD_eq : D = horizonScale (affineMean P N B u) T)
        (_hL : M * D ≤ (L : ℝ)) (_hLub : (L : ℝ) < M * D + 1) (_hLnat : 1 ≤ L)
        (Cand : Time → Finset Time) (_hCand_le : ∀ t' c, c ∈ Cand t' → c ≤ t')
        (_hCand_hor : ∀ t', (∃ c, c ∈ Cand t') →
          (t' : ℝ) ≤ T ∧ (t' : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T)
        (BoxAt : Time → ℤ → Finset ℤ) (ycAt ydefAt : Time → ℤ → ℤ)
        (_hBcard : ∀ t' i, ((BoxAt t' i).card : ℝ) ≤ (L : ℝ) + 1)
        (_hBdist : ∀ t' i, ∀ y ∈ BoxAt t' i, |((y : ℝ)) - ((ycAt t' i : ℤ) : ℝ)| ≤ (L : ℝ))
        (_hydef : ∀ t' i, ydefAt t' i ∈ BoxAt t' i)
        (t : Time) (l : List ℤ) (i_end : ℤ),
          P.real (tailChain Cand
            (fun t' i c => fstopJ P N B read u ν h ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) Cand t' c)
            (fun t' i => endNonStopJ P N B read u ν h ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) Cand t')
            i_end t l) ≤ ((2 * C_b + C_N) / M) ^ l.length := by
  obtain ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, hone_all⟩ :=
    one_stop_max_ratioJ.{v} hα C_N hC_N u ν h hfrac_pos
  refine ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, ?_⟩
  intro S _ P _ N B hM hd read hread hread_eq hvel M T D L
    hM1 hT hD hD_eq hL hLub hLnat Cand hCand_le hCand_hor BoxAt ycAt ydefAt hBcard hBdist hydef t l i_end
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hp : (0 : ℝ) ≤ (2 * C_b + C_N) / M := by positivity
  have hJne : ∀ t' i, (BoxAt t' i).Nonempty := fun t' i => ⟨ydefAt t' i, hydef t' i⟩
  apply tailChain_real_le P Cand
    (fun t' i c => fstopJ P N B read u ν h ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) Cand t' c)
    (fun t' i => endNonStopJ P N B read u ν h ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) Cand t')
    (pastScoreMs (N := N) (B := B) read) (futScoreMs (N := N) (B := B) read) hp
  · intro t' i c
    exact fstopJ_amb_meas hread hM u ν h ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) (hJne t' i) Cand t' c
  · intro t' i c hc
    exact fstopJ_past_meas (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) (hJne t' i) Cand (fun c hc => hCand_le t' c hc) hc
  · intro t' i c hc
    exact fstopJ_fut_meas (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) (hJne t' i) Cand (fun c hc => hCand_le t' c hc) hc
  · intro t' i
    exact fstopJ_disj (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) Cand t'
  · intro t' i_end
    exact endNonStopJ_amb_meas hread hM u ν h ((C_thr + 1) * (L : ℝ)) (BoxAt t' i_end) (hJne t' i_end) Cand t'
  · intro t' i_end
    exact endNonStopJ_past_meas (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) (BoxAt t' i_end) (hJne t' i_end) Cand t'
  · intro t' i_end
    exact measureReal_le_one
  · intro t' c hc A hA
    exact pastScoreMs_mono (N := N) (B := B) (read := read) (hCand_le t' c hc) hA
  · intro c A Bset hA hB
    exact fut_left_real_mul (P := P) (N := N) (B := B) hread_eq hM c hA hB
  · intro t' i
    by_cases hne : ∃ c, c ∈ Cand t'
    · have hor := hCand_hor t' hne
      exact hone_all S P N B hM hd read hread hread_eq hvel Cand t'
        hM1 hT hD hD_eq hL hLub hLnat (fun c hc => hCand_le t' c hc) hor.1 hor.2
        (BoxAt t' i) (ycAt t' i) (ydefAt t' i) (hBcard t' i) (hBdist t' i) (hydef t' i)
    · have hCe : Cand t' = (∅ : Finset Time) := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro hmem
        exact hne hmem
      rw [hCe]
      simpa using hp

end AffineTails
end TetrominoDeposition.Speed
