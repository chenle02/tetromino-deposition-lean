/-
Le Chen. Unit (iii) AffineTails: chosen output-slope pair for a high `maxScore`
window, chosen maximizing input `xOf`, and the per-cut extension failure event
used in the `maxScore` one-stop bound.
-/
module

public import TetrominoDeposition.Speed.AffineTails.MaxTest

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

/-- Generic first element of list `l` with `R < f a`, defaulting to `adef`. -/
def pickL {α : Type*} (f : α → ℝ) (R : ℝ) (adef : α) : List α → α
  | [] => adef
  | a :: l => if R < f a then a else pickL f R adef l

lemma pickL_spec {α : Type*} {f : α → ℝ} {R : ℝ} {adef : α} {Pmem : α → Prop} :
    ∀ (l : List α) (_hl : ∀ a ∈ l, Pmem a) (_ha : Pmem adef)
      (_hex : ∃ a ∈ l, R < f a),
      Pmem (pickL f R adef l) ∧ R < f (pickL f R adef l) := by
  intro l
  induction l with
  | nil => intro _ _ hex; simp at hex
  | cons a l ih =>
      intro hl ha hex
      by_cases h : R < f a
      · rw [pickL, ite_eq_left h]
        exact ⟨hl a (by simp), h⟩
      · rw [pickL, ite_eq_right h]
        apply ih (fun b hb => hl b (List.mem_cons_of_mem a hb)) ha
        obtain ⟨b, hb, hbR⟩ := hex
        have hb' : b ∈ l := by
          rcases List.mem_cons.mp hb with heq | heq
          · subst b; exact (h hbR).elim
          · exact heq
        exact ⟨b, hb', hbR⟩

lemma pickL_fiber_meas {α : Type*} {read : Counts × Marks → ScoreField}
    {R : ℝ} {a_cut : Time} {f : α → S → ℝ} {adef : α} {l : List α}
    (hfm : ∀ a : α, MeasurableSet[futScoreMs (N := N) (B := B) read a_cut]
      {ω : S | R < f a ω}) (v : α) :
    MeasurableSet[futScoreMs (N := N) (B := B) read a_cut]
      {ω : S | pickL (fun a => f a ω) R adef l = v} := by
  classical
  induction l generalizing adef with
  | nil =>
      have hset : {ω : S | pickL (fun a => f a ω) R adef [] = v} =
          (if adef = v then Set.univ else ∅) := by
        ext ω
        by_cases h : adef = v <;> simp [pickL, h]
      rw [hset]
      by_cases h : adef = v <;> simp [h]
  | cons a l ih =>
      have hhigh := hfm a
      have hset : {ω : S | pickL (fun a => f a ω) R adef (a :: l) = v} =
          {ω | R < f a ω} ∩ {ω : S | a = v} ∪
          {ω | ¬ (R < f a ω)} ∩
            {ω : S | pickL (fun a => f a ω) R adef l = v} := by
        ext ω
        simp only [pickL, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases h : R < f a ω <;> simp [h]
      rw [hset]
      have ha_set : MeasurableSet[futScoreMs (N := N) (B := B) read a_cut] {ω : S | a = v} := by
        by_cases hav : a = v <;> simp [hav]
      have hm1 : MeasurableSet[futScoreMs (N := N) (B := B) read a_cut]
          ({ω | R < f a ω} ∩ {ω : S | a = v}) := hhigh.inter ha_set
      have hm2 : MeasurableSet[futScoreMs (N := N) (B := B) read a_cut]
          ({ω | ¬ (R < f a ω)} ∩ {ω : S | pickL (fun a => f a ω) R adef l = v}) :=
        hhigh.compl.inter (ih (adef := adef))
      exact hm1.union hm2

/-- Default chosen pair for box `i` at slope `-h`. -/
def pairDef (L : ℕ) (i : ℤ) (h : ℝ) : ℤ × ↥(slopes2 h) :=
  (i * (L : ℤ), ⟨-h, mem_slopes2.mpr (Or.inl rfl)⟩)

/-- Candidate pair list over box `i` and the two slopes `±h`. -/
def pairSubList (L : ℕ) (i : ℤ) (h : ℝ) : List (ℤ × ↥(slopes2 h)) :=
  ((boxI L i).toList.map (fun y => (y, (⟨-h, mem_slopes2.mpr (Or.inl rfl)⟩ : ↥(slopes2 h))))) ++
  ((boxI L i).toList.map (fun y => (y, (⟨h, mem_slopes2.mpr (Or.inr rfl)⟩ : ↥(slopes2 h)))))

/-- Score of a candidate pair on window `(min c t, t]`. -/
def pairScore (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν : ℝ) (c t : Time)
    (a : ℤ × ↥(slopes2 h)) (ω : S) : ℝ :=
  wScoreR P N B read u ν a.2.val a.1 (wCT c t) ω

lemma pairSubList_mem_pred {L : ℕ} (_hL : 1 ≤ L) (i : ℤ) (h : ℝ) :
    ∀ a ∈ pairSubList L i h, a.1 ∈ boxI L i := by
  intro a ha
  simp only [pairSubList, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨b, hb, heq⟩ | ⟨b, hb, heq⟩
  · rw [← heq]; exact Finset.mem_toList.mp hb
  · rw [← heq]; exact Finset.mem_toList.mp hb

lemma pairSubList_hex_of_maxTest {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {L : ℕ} {i : ℤ} {c t : Time} {ω : S}
    (hL : 1 ≤ L) (hω : ω ∈ maxTestSet P N B read u ν h R L i c t) :
    ∃ a ∈ pairSubList L i h, R < pairScore P N B read u ν c t a ω := by
  have hm := (mem_maxTestSet_iff (P := P) (read := read) hL i c t).mp hω
  obtain ⟨y, hy, θ, hθ, hw⟩ := hm
  rw [mem_slopes2] at hθ
  rcases hθ with hθ' | hθ'
  · subst θ
    refine ⟨(y, ⟨-h, mem_slopes2.mpr (Or.inl rfl)⟩), ?_, hw⟩
    simp only [pairSubList, List.mem_append, List.mem_map]
    exact Or.inl ⟨y, Finset.mem_toList.mpr hy, rfl⟩
  · subst θ
    refine ⟨(y, ⟨h, mem_slopes2.mpr (Or.inr rfl)⟩), ?_, hw⟩
    simp only [pairSubList, List.mem_append, List.mem_map]
    exact Or.inr ⟨y, Finset.mem_toList.mpr hy, rfl⟩

/-- Chosen pair on `(c, t]` for `maxScore` witness. -/
def pairPick (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν h R : ℝ) (L : ℕ) (i : ℤ) (c t : Time) (ω : S) :
    ℤ × ↥(slopes2 h) :=
  pickL (fun a : ℤ × ↥(slopes2 h) => pairScore P N B read u ν c t a ω) R
    (pairDef L i h) (pairSubList L i h)

lemma pairPick_mem {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {L : ℕ} {i : ℤ} {c t : Time} {ω : S} (hL : 1 ≤ L)
    (hω : ω ∈ maxTestSet P N B read u ν h R L i c t) :
    (pairPick P N B read u ν h R L i c t ω).1 ∈ boxI L i ∧
      R < pairScore P N B read u ν c t (pairPick P N B read u ν h R L i c t ω) ω := by
  unfold pairPick
  refine pickL_spec (Pmem := fun a : ℤ × ↥(slopes2 h) => a.1 ∈ boxI L i)
    (pairSubList L i h) (pairSubList_mem_pred hL i h) (ydef_mem_boxI hL i) ?_
  exact pairSubList_hex_of_maxTest hL hω

lemma pairPick_fiber_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (L : ℕ) {c t : Time} (hc : c ≤ t) (i : ℤ)
    (v : ℤ × ↥(slopes2 h)) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      {ω | pairPick P N B read u ν h R L i c t ω = v} := by
  apply pickL_fiber_meas (a_cut := c) (adef := pairDef L i h) (l := pairSubList L i h)
  intro a
  exact wScoreR_gt_right (P := P) (N := N) (B := B) (read := read) u ν a.2.val a.1 (le_min le_rfl hc) R

/-- Triple of chosen output, chosen slope (in the finite slope subtype), and
maximizing input for that output and slope on `(c, t]`. -/
def tripleX (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν h R : ℝ) (L : ℕ) (i : ℤ) (c t : Time) (ω : S) :
    (ℤ × ↥(slopes2 h)) × ℤ :=
  (pairPick P N B read u ν h R L i c t ω,
    xOf N B read u (pairPick P N B read u ν h R L i c t ω).2.val
      (pairPick P N B read u ν h R L i c t ω).1 (wCT c t) ω)

lemma tripleX_fiber_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (L : ℕ) {c t : Time} (hc : c ≤ t) (i : ℤ)
    (v : (ℤ × ↥(slopes2 h)) × ℤ) :
    MeasurableSet[futScoreMs (N := N) (B := B) read c]
      {ω | tripleX P N B read u ν h R L i c t ω = v} := by
  obtain ⟨va, vx⟩ := v
  have hset : {ω : S | tripleX P N B read u ν h R L i c t ω = (va, vx)} =
      {ω | pairPick P N B read u ν h R L i c t ω = va} ∩
      {ω | xOf N B read u va.2.val va.1 (wCT c t) ω = vx} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, tripleX]
    constructor
    · intro hmem
      have h1 : pairPick P N B read u ν h R L i c t ω = va := congrArg Prod.fst hmem
      have h2 : xOf N B read u (pairPick P N B read u ν h R L i c t ω).2.val
          (pairPick P N B read u ν h R L i c t ω).1 (wCT c t) ω = vx := congrArg Prod.snd hmem
      rw [h1] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      apply Prod.ext h1
      rw [h1]
      exact h2
  rw [hset]
  exact (pairPick_fiber_meas (read := read) u ν h R L hc i va).inter
    (xOf_fiber_meas_right (N := N) (B := B) (read := read) u va.2.val va.1 (le_min le_rfl hc) vx)

/-- Extension failure set for the random pair's slope and maximizing input. -/
def pairBadM (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν L₀ h R : ℝ) (L : ℕ) (i : ℤ)
    (c t : Time) : Set S :=
  {ω | ω ∈ extFail P N B read u ν ((tripleX P N B read u ν h R L i c t ω).1.2.val) L₀ c
      (tripleX P N B read u ν h R L i c t ω).2}

/-- Bad extension event at the random chosen `(y, θ)` and maximizing input. -/
lemma pairBadM_amb_meas {read : Counts × Marks → ScoreField}
    (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν L₀ h R : ℝ) (L : ℕ) (i : ℤ) {c t : Time} (hc : c ≤ t) :
    MeasurableSet (pairBadM P N B read u ν L₀ h R L i c t) := by
  have hset : pairBadM P N B read u ν L₀ h R L i c t =
      ⋃ v : (ℤ × ↥(slopes2 h)) × ℤ,
        ({ω : S | tripleX P N B read u ν h R L i c t ω = v} ∩
          extFail P N B read u ν v.1.2.val L₀ c v.2) := by
    ext ω
    simp only [pairBadM, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hω
      exact ⟨_, rfl, hω⟩
    · rintro ⟨v, hXv, hFv⟩
      rw [hXv]
      exact hFv
  rw [hset]
  apply MeasurableSet.iUnion
  intro v
  exact (futScoreMs_le read hread hM c (tripleX_fiber_meas u ν h R L hc i v)).inter
    (pastScoreMs_le read hread hM c (extFail_left_meas u ν v.1.2.val L₀ c v.2))

lemma pairBadM_prob_le {α : unitInterval} {read : Counts × Marks → ScoreField}
    (hread : Measurable read)
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hα : 0 < (α : ℝ)) (hM : MarkedClocks α P N B) (C_N h : ℝ) (hd : NearbySpec.{v} C_N)
    (hC_N : 0 < C_N) (hfrac_pos : 0 < h)
    (hvel : ∀ θ' : ℝ, |θ'| ≤ h → velocity P N (marks ∘ B) (u + θ') =
      velocity P N (marks ∘ B) u + ν * θ')
    {T D : ℝ} (hT : 1 ≤ T) (hD_eq : D = horizonScale (affineMean P N B u) T)
    (L : ℕ) (R : ℝ) (Cand : Time → Finset Time) (i : ℤ) {c t : Time}
    (hc : c ∈ Cand t) (hCand_le : ∀ c ∈ Cand t, c ≤ t) (hL : 1 ≤ L) (hcT : (c : ℝ) ≤ T)
    {L₀ : ℝ} (hL₀pos : 0 < L₀) :
    P.real (fstopM P N B read u ν h R L Cand t i c ∩ pairBadM P N B read u ν L₀ h R L i c t) ≤
      P.real (fstopM P N B read u ν h R L Cand t i c) * ((C_N * D) / L₀) := by
  have hc_le : c ≤ t := hCand_le c hc
  have hDpos : 0 < D := by
    rw [hD_eq]
    exact lt_of_lt_of_le one_pos (horizonScale_ge_one hα hM u hT)
  have hCD : 0 ≤ (C_N * D) / L₀ := div_nonneg (mul_nonneg hC_N.le hDpos.le) hL₀pos.le
  have hFp : ∀ v : (ℤ × ↥(slopes2 h)) × ℤ,
      P.real (extFail P N B read u ν v.1.2.val L₀ c v.2) ≤ (C_N * D) / L₀ :=
    fun v => extFail_prob_le (P := P) (N := N) (B := B) (θ := v.1.2.val) hread_eq hα hM C_N h hd hC_N
      hfrac_pos (slopes2_abs_le hfrac_pos v.1.2.property) hvel hT hD_eq c hcT hL₀pos v.2
  unfold pairBadM
  exact prob_param_fibres_real_le (P := P) hread hread_eq hM
    (tripleX P N B read u ν h R L i c t)
    (fun v => tripleX_fiber_meas (P := P) (N := N) (B := B) (read := read) u ν h R L hc_le i v)
    (fstopM P N B read u ν h R L Cand t i c)
    (fstopM_fut_meas (P := P) (N := N) (B := B) (read := read) u ν h R L hL Cand
      (fun c hc => hCand_le c hc) hc i)
    (fun v : (ℤ × ↥(slopes2 h)) × ℤ => extFail P N B read u ν v.1.2.val L₀ c v.2)
    (fun v => extFail_left_meas (P := P) (N := N) (B := B) (read := read) u ν v.1.2.val L₀ c v.2)
    hCD hFp

/-- One-stop bound for `fstopM` (two-slope `maxScore` on each box) with common
`κ, C_b, C_thr` before models. -/
lemma one_stop_max_ratio {α : unitInterval} (hα : 0 < (α : ℝ))
    (C_N : ℝ) (hC_N : 0 < C_N) (u ν h : ℝ) (hfrac_pos : 0 < h) :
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
          P.real (⋃ c ∈ Cand t, fstopM P N B read u ν h ((C_thr + 1) * (L : ℝ)) L Cand t i c) ≤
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
  · intro S _ P _ N B hM hd read hread hread_eq hvel Cand t i M T D L hM1 hT hD hD_eq hL hLub hLnat
      hCand_le htT hhor
    have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
    have hDpos : 0 < D := lt_of_lt_of_le one_pos hD
    have hLpos : (0 : ℝ) < (L : ℝ) := by nlinarith
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := hLpos.le
    have hR_def : (((max CthA CthB) + 1) * (L : ℝ)) - (L : ℝ) = (max CthA CthB) * (L : ℝ) := by ring
    have hJcard : ((boxI L i).card : ℝ) ≤ (L : ℝ) + 1 := by
      rw [boxI_card hLnat]; linarith
    have hJdist : ∀ y ∈ boxI L i, |((y : ℝ) - ((i * (L : ℤ) : ℤ) : ℝ))| ≤ (L : ℝ) :=
      fun y hy => boxI_dist hLnat hy
    have hGθ_prob : ∀ θ ∈ slopes2 h,
        P.real {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
          wScoreR P N B read u ν θ y (initialWindow t) ω} ≤ (max CbA CbB) / M := by
      intro θ hθmem
      rw [mem_slopes2] at hθmem
      rcases hθmem with hθ' | hθ'
      · subst θ
        have hhor1 : (t : ℝ) + (KA : ℝ) * (L : ℝ) ≤ 2 * T := by
          have hk : (KA : ℝ) ≤ ((max KA KB : ℕ) : ℝ) := by exact_mod_cast Nat.le_max_left KA KB
          nlinarith [mul_le_mul_of_nonneg_right hk hL0]
        have h1 := hboxA S P N B hM hd hvel hM1 hT hD hD_eq hL hLub hJcard hJdist hhor1
        have hsub : {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) < affineScore P N B u ν (-h) y t ω} ⊆
            {ω : S | ∃ y ∈ boxI L i, CthA * (L : ℝ) < affineScore P N B u ν (-h) y t ω} := by
          rintro ω ⟨y, hy, hyR⟩
          have hmul : CthA * (L : ℝ) ≤ (max CthA CthB) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left CthA CthB) hL0
          exact ⟨y, hy, lt_of_le_of_lt hmul hyR⟩
        have h2 := (measureReal_mono hsub).trans h1
        have h3 : CbA / M ≤ (max CbA CbB) / M := by
          gcongr
          exact le_max_left _ _
        have hbase : P.real {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
            affineScore P N B u ν (-h) y t ω} ≤ (max CbA CbB) / M := le_trans h2 h3
        have hae : {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
            wScoreR P N B read u ν (-h) y (initialWindow t) ω} =ᵐ[P]
            {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) < affineScore P N B u ν (-h) y t ω} := by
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
        have h1 := hboxB S P N B hM hd hvel hM1 hT hD hD_eq hL hLub hJcard hJdist hhor2
        have hsub : {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) < affineScore P N B u ν h y t ω} ⊆
            {ω : S | ∃ y ∈ boxI L i, CthB * (L : ℝ) < affineScore P N B u ν h y t ω} := by
          rintro ω ⟨y, hy, hyR⟩
          have hmul : CthB * (L : ℝ) ≤ (max CthA CthB) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right CthA CthB) hL0
          exact ⟨y, hy, lt_of_le_of_lt hmul hyR⟩
        have h2 := (measureReal_mono hsub).trans h1
        have h3 : CbB / M ≤ (max CbA CbB) / M := by
          gcongr
          exact le_max_right _ _
        have hbase : P.real {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
            affineScore P N B u ν h y t ω} ≤ (max CbA CbB) / M := le_trans h2 h3
        have hae : {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
            wScoreR P N B read u ν h y (initialWindow t) ω} =ᵐ[P]
            {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) < affineScore P N B u ν h y t ω} := by
          filter_upwards [search_event (cell_inputs hM).1] with ω hω
          apply exists_congr
          intro y
          apply and_congr_right
          intro _
          rw [wScoreR_eq_winAffineScore hread_eq u ν h y (initialWindow t) ω hω.1 hω.2,
            winAffineScore_initialWindow]
        rw [measureReal_congr hae]
        exact hbase
    set G : Set S := ⋃ θ ∈ slopes2 h, {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
      wScoreR P N B read u ν θ y (initialWindow t) ω} with hG_def
    have hG_prob : P.real G ≤ 2 * ((max CbA CbB) / M) := by
      rw [hG_def]
      have hsum := measureReal_biUnion_finset_le (μ := P) (slopes2 h)
        (fun θ : ℝ => {ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
          wScoreR P N B read u ν θ y (initialWindow t) ω})
      have hcard : ((slopes2 h).card : ℝ) ≤ 2 := by
        have hc_nat : (slopes2 h).card ≤ 2 := by
          have h1 : (slopes2 h).card ≤ ({h} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
          rw [Finset.card_singleton] at h1
          exact h1
        exact_mod_cast hc_nat
      have hsum_le : ∑ θ ∈ slopes2 h, P.real ({ω : S | ∃ y ∈ boxI L i, (max CthA CthB) * (L : ℝ) <
          wScoreR P N B read u ν θ y (initialWindow t) ω}) ≤ ∑ θ ∈ slopes2 h, ((max CbA CbB) / M) :=
        Finset.sum_le_sum (fun θ hθ => hGθ_prob θ hθ)
      have hsum_const : (∑ θ ∈ slopes2 h, ((max CbA CbB) / M)) = ((slopes2 h).card : ℝ) * ((max CbA CbB) / M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hlast : ((slopes2 h).card : ℝ) * ((max CbA CbB) / M) ≤ 2 * ((max CbA CbB) / M) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      linarith
    have hsub : P.real (⋃ c ∈ Cand t, fstopM P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c) ≤
        P.real (G ∪ ⋃ c ∈ Cand t, (fstopM P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c ∩
          pairBadM P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) L i c t)) := by
      apply real_le_of_ae_subset P
      filter_upwards [search_event (cell_inputs hM).1] with ω hω hmem
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨c, hc, hAc⟩ := hmem
      by_cases hE : ω ∈ pairBadM P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) L i c t
      · apply Or.inr
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨c, hc, hAc, hE⟩
      · apply Or.inl
        have hct : c ≤ t := hCand_le c hc
        have hAc_pair := (mem_fstopM (P := P) (read := read)).mp hAc
        have hyP := pairPick_mem (P := P) (read := read) (u := u) (ν := ν) (h := h) (R := (((max CthA CthB) + 1) * (L : ℝ))) hLnat hAc_pair.1
        have hExt : -((L : ℝ)) ≤ wScoreR P N B read u ν ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) (xOf N B read u ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1) (wCT c t) ω) (initialWindow c) ω := by
          apply not_lt.mp
          simpa only [pairBadM, tripleX, extFail, Set.mem_ofPred_eq] using hE
        have hhyR : ((((max CthA CthB) + 1) * (L : ℝ))) < wScoreR P N B read u ν ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1) (⟨(c, t), hct⟩ : Window) ω := by
          rw [← wCT_eq hct]
          have h2 := hyP.2
          dsimp only [pairScore] at h2
          exact h2
        obtain ⟨q₁, hpass1, hval1⟩ := xOf_spec (P := P) (N := N) (B := B) hread_eq u ν ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1) (wCT c t) ω hω.1 hω.2
        rw [wCT_eq hct] at hpass1 hval1 hExt
        dsimp only at hpass1 hval1 hExt
        rw [show initialWindow c = (⟨(0, c), bot_le⟩ : Window) from rfl] at hExt
        have hjoin := wScoreR_join_lower (P := P) (N := N) (B := B) hread_eq u ν ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val)
          (t0 := (0 : Time)) (t1 := c) (t2 := t) (bot_le : (0 : Time) ≤ c) hct
          (x := (xOf N B read u ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1) (⟨(c, t), hct⟩ : Window) ω)) (y := ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1)) (q₁ := q₁) ω hω.1 hω.2 hpass1 hval1
        have hw_eq : wScoreR P N B read u ν ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1) (⟨(0, t), le_trans (bot_le : (0 : Time) ≤ c) hct⟩ : Window) ω =
            wScoreR P N B read u ν ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1) (initialWindow t) ω := rfl
        rw [hw_eq] at hjoin
        have hθmem : ((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val) ∈ slopes2 h := (pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.property
        rw [hG_def]
        apply Set.mem_iUnion.mpr
        refine ⟨((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).2.val), ?_⟩
        apply Set.mem_iUnion.mpr
        refine ⟨hθmem, ?_⟩
        refine ⟨((pairPick P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L i c t ω).1), hyP.1, ?_⟩
        linarith
    have hAc_meas : ∀ c ∈ Cand t, MeasurableSet (fstopM P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c) := by
      intro c hc
      have hF := fstopM_fut_meas (P := P) (N := N) (B := B) (read := read) u ν h (((max CthA CthB) + 1) * (L : ℝ)) L hLnat Cand
        (fun c hc => hCand_le c hc) hc i
      exact futScoreMs_le read hread hM c hF
    have hV_le : P.real (⋃ c ∈ Cand t, (fstopM P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c ∩
        pairBadM P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) L i c t)) ≤ (C_N * D) / (L : ℝ) := by
      have hpF0 : (0 : ℝ) ≤ (C_N * D) / (L : ℝ) := by positivity
      calc P.real (⋃ c ∈ Cand t, (fstopM P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c ∩
              pairBadM P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) L i c t))
          ≤ ∑ c ∈ Cand t, P.real (fstopM P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c ∩
              pairBadM P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) L i c t) :=
            measureReal_biUnion_finset_le (μ := P) _ _
        _ ≤ ∑ c ∈ Cand t, (P.real (fstopM P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c) * ((C_N * D) / (L : ℝ))) := by
            apply Finset.sum_le_sum
            intro c hc
            have hc_le : c ≤ t := hCand_le c hc
            have hcc : (c : ℝ) ≤ T := by
              have h1 : (c : ℝ) ≤ (t : ℝ) := by exact_mod_cast hc_le
              linarith
            exact pairBadM_prob_le hread hread_eq hα hM C_N h hd hC_N hfrac_pos hvel hT hD_eq
              L (((max CthA CthB) + 1) * (L : ℝ)) Cand i hc hCand_le hLnat hcc hLpos
        _ = (∑ c ∈ Cand t, P.real (fstopM P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c)) * ((C_N * D) / (L : ℝ)) := by
            rw [← Finset.sum_mul]
        _ = P.real (⋃ c ∈ Cand t, fstopM P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c) * ((C_N * D) / (L : ℝ)) := by
            rw [measureReal_biUnion_finset (μ := P) (fstopM_disj u ν h (((max CthA CthB) + 1) * (L : ℝ)) L hLnat Cand t i) hAc_meas]
        _ ≤ 1 * ((C_N * D) / (L : ℝ)) :=
            mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
        _ = (C_N * D) / (L : ℝ) := one_mul _
    have hCNL : (C_N * D) / (L : ℝ) ≤ C_N / M := by
      rw [div_le_div_iff₀ hLpos hMpos]
      have hm := mul_le_mul_of_nonneg_left hL hC_N.le
      nlinarith [hm]
    have h_union := measureReal_union_le (μ := P) G (⋃ c ∈ Cand t, (fstopM P N B read u ν h (((max CthA CthB) + 1) * (L : ℝ)) L Cand t i c ∩
      pairBadM P N B read u ν (L : ℝ) h (((max CthA CthB) + 1) * (L : ℝ)) L i c t))
    have hdiv2 : (2 * (max CbA CbB) + C_N) / M = 2 * ((max CbA CbB) / M) + C_N / M := by
      rw [add_div]
      ring
    rw [hdiv2]
    linarith

end AffineTails
end TetrominoDeposition.Speed
