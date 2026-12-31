/-
Le Chen. Choices that read the past of an independent sequence. For T:ring-sign: Book, Chapter
13 (the anchors have the required laws, a prescribed block).
-/
module

public import TetrominoDeposition.Ring.PairLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Ring.Sign

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {E : Type} [MeasurableSpace E] {ν : Measure E} {W : Ω → ℕ → E}

/-- The first n entries. -/
def past (w : ℕ → E) (n : ℕ) : List E := (List.range n).map w

omit [MeasurableSpace E] in
@[simp] lemma past_length (w : ℕ → E) (n : ℕ) : (past w n).length = n := by
  simp [past]

omit [MeasurableSpace E] in
lemma past_succ (w : ℕ → E) (n : ℕ) : past w (n+1) = past w n ++ [w n] := by
  simp [past, List.range_succ]

omit [MeasurableSpace E] in
lemma past_take (w : ℕ → E) {j n : ℕ} (h : j ≤ n) : (past w n).take j = past w j := by
  simp [past, ← List.map_take, List.take_range, h]

omit [MeasurableSpace E] in
lemma past_congr {v w : ℕ → E} {n : ℕ} (h : ∀ i < n, v i = w i) : past v n = past w n :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

omit [MeasurableSpace E] in
lemma past_ofFn (w : ℕ → E) (n : ℕ) : past w n = List.ofFn (fun j : Fin n => w j.val) := by
  rw [past, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

variable [Countable E] [MeasurableSingletonClass E]

lemma past_meas {F : Type*} [MeasurableSpace F] (hW : Measurable W) (f : List E → F) (n : ℕ) :
    Measurable (fun ω => f (past (W ω) n)) := by
  simp_rw [past_ofFn]
  have h : Measurable (fun ω => fun j : Fin n => W ω j.val) :=
    Measurable.of_eval fun j => hW.eval
  exact (measurable_of_countable (fun v : Fin n → E => f (List.ofFn v))).comp h

lemma past_event (hW : Measurable W) (A : Set (List E)) (n : ℕ) :
    MeasurableSet {ω | past (W ω) n ∈ A} := by
  classical
  have h := past_meas hW (fun l => decide (l ∈ A)) n (measurableSet_singleton true)
  convert h using 1
  ext ω
  simp

/-- The next entry is independent of the past. -/
lemma past_next (h : IID P ν W) (n : ℕ) (A : Set (List E)) (B : Set E) :
    P ({ω | past (W ω) n ∈ A} ∩ {ω | W ω n ∈ B}) = P {ω | past (W ω) n ∈ A} * ν B := by
  have hi := h.2.1.indepFun_finset (Finset.range n) {n} (by simp) (fun i => h.1.eval)
  let U : Set (Finset.range n → E) := {v | ∃ w : ℕ → E, (∀ i, w i.val = v i) ∧ past w n ∈ A}
  let V : Set (({n} : Finset ℕ) → E) := {v | v ⟨n, by simp⟩ ∈ B}
  have hU : {ω | past (W ω) n ∈ A} = (fun ω (i : Finset.range n) => W ω i) ⁻¹' U := by
    ext ω
    constructor
    · exact fun ha => ⟨W ω, fun _ => rfl, ha⟩
    · rintro ⟨w, hw, ha⟩
      rwa [mem_ofPred_eq, past_congr fun i hi => (hw ⟨i, Finset.mem_range.mpr hi⟩).symm]
  have hV : {ω | W ω n ∈ B} = (fun ω (i : ({n} : Finset ℕ)) => W ω i) ⁻¹' V := rfl
  have hB : P {ω | W ω n ∈ B} = ν B := by
    rw [← (h.2.2 n).map_eq, Measure.map_apply_of_aemeasurable (h.2.2 n).aemeasurable
      B.to_countable.measurableSet]
    rfl
  rw [← hB, hU, hV]
  exact hi.measure_inter_preimage_eq_mul U V U.to_countable.measurableSet
    V.to_countable.measurableSet

/-- If the set allowed at time i has a mass that does not depend on the past, the masses
multiply. -/
theorem past_mass [IsProbabilityMeasure P] (h : IID P ν W) (G : List E → Set E) (q : ℕ → ℝ≥0∞)
    (hG : ∀ l, ν (G l) = q l.length) (n : ℕ) :
    P {ω | ∀ i < n, W ω i ∈ G (past (W ω) i)} = ∏ i ∈ Finset.range n, q i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let A : Set (List E) := {l | ∀ i (hi : i < l.length), l[i] ∈ G (l.take i)}
    have hA (m : ℕ) : {ω | ∀ i < m, W ω i ∈ G (past (W ω) i)} = {ω | past (W ω) m ∈ A} := by
      ext ω
      simp only [mem_ofPred_eq, A, past_length]
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      rw [past_take _ hi.le]
      simp [past]
    have e : {ω | ∀ i < n+1, W ω i ∈ G (past (W ω) i)} =
        ⋃ l : List E, ({ω | past (W ω) n ∈ A ∩ {l}} ∩ {ω | W ω n ∈ G l}) := by
      ext ω
      have hs := Set.ext_iff.mp (hA n) ω
      simp only [mem_ofPred_eq] at hs
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_singleton_iff, ← hs]
      constructor
      · exact fun ha => ⟨_, ⟨fun i hi => ha i (by omega), rfl⟩, ha n (by omega)⟩
      · rintro ⟨l, ⟨ha, rfl⟩, hn⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact ha i hi
        · exact hn
    have e' : {ω | past (W ω) n ∈ A} = ⋃ l : List E, {ω | past (W ω) n ∈ A ∩ {l}} := by
      ext ω
      simp
    have hd : Pairwise (Disjoint on fun l : List E => {ω | past (W ω) n ∈ A ∩ {l}}) := by
      intro l l' hl
      refine Set.disjoint_left.mpr fun ω h₁ h₂ => hl ?_
      exact h₁.2.symm.trans h₂.2
    have hm (l : List E) : MeasurableSet {ω | past (W ω) n ∈ A ∩ {l}} := past_event h.1 _ n
    have hn (l : List E) : MeasurableSet {ω | W ω n ∈ G l} :=
      (h.1.eval : Measurable fun ω => W ω n) (G l).to_countable.measurableSet
    rw [e, measure_iUnion (fun l l' hl => (hd hl).mono inter_subset_left inter_subset_left)
      (fun l => (hm l).inter (hn l)), Finset.prod_range_succ, ← ih, hA n, e', measure_iUnion hd hm,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun l => ?_
    rw [past_next h n]
    by_cases hl : l.length = n
    · rw [hG, hl]
    · have : {ω | past (W ω) n ∈ A ∩ {l}} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨_, rfl⟩
        exact hl (past_length _ _)
      rw [this, measure_empty, zero_mul, zero_mul]

/-- A block of m ticks that starts at time J. -/
theorem block_mass [IsProbabilityMeasure P] (h : IID P ν W) (G : List E → Set E) (q : ℝ≥0∞)
    (J m : ℕ) (hG : ∀ l : List E, J ≤ l.length → l.length < J + m → ν (G l) = q) :
    P {ω | ∀ i, J ≤ i → i < J + m → W ω i ∈ G (past (W ω) i)} = q ^ m := by
  classical
  have : IsProbabilityMeasure ν := by
    rw [← (h.2.2 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (h.2.2 0).aemeasurable).mpr inferInstance
  let G' : List E → Set E := fun l => if J ≤ l.length ∧ l.length < J + m then G l else univ
  have hm := past_mass h G' (fun i => if J ≤ i ∧ i < J + m then q else 1) (fun l => by
    unfold G'
    split_ifs with hl
    · exact hG l hl.1 hl.2
    · exact measure_univ) (J + m)
  have e : {ω | ∀ i, J ≤ i → i < J + m → W ω i ∈ G (past (W ω) i)} =
      {ω | ∀ i < J + m, W ω i ∈ G' (past (W ω) i)} := by
    ext ω
    refine forall_congr' fun i => ?_
    simp only [G', past_length]
    by_cases hJ : J ≤ i
    · by_cases hi : i < J + m <;> simp [hJ, hi]
    · simp [hJ]
  rw [e, hm, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  have : (Finset.range (J+m)).filter (fun i => J ≤ i ∧ i < J + m) = Finset.Ico J (J+m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- A map that reads the past and always has the law ρ gives an independent sequence. -/
theorem past_iid [IsProbabilityMeasure P] (h : IID P ν W) {F : Type} [MeasurableSpace F]
    {ρ : Measure F} [IsProbabilityMeasure ρ] (f : List E → E → F)
    (hf : ∀ l, HasLaw (f l) ρ ν) :
    IID P ρ (fun ω i => f (past (W ω) i) (W ω i)) := by
  classical
  have mz (i : ℕ) : Measurable (fun ω => f (past (W ω) i) (W ω i)) := by
    have hv : Measurable (fun ω => fun j : Fin (i+1) => W ω j.val) :=
      Measurable.of_eval fun j => h.1.eval
    have := (measurable_of_countable (fun v : Fin (i+1) → E =>
      f (List.ofFn fun j : Fin i => v j.castSucc) (v (Fin.last i)))).comp hv
    simpa only [comp_def, past_ofFn, Fin.val_castSucc, Fin.val_last] using this
  have cyl (S : Finset ℕ) (B : ℕ → Set F) (hB : ∀ i ∈ S, MeasurableSet (B i)) :
      P (⋂ i ∈ S, (fun ω => f (past (W ω) i) (W ω i)) ⁻¹' B i) = ∏ i ∈ S, ρ (B i) := by
    obtain ⟨n, hn⟩ : ∃ n, ∀ i ∈ S, i < n := ⟨S.sup id + 1, fun i hi =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    have hm := past_mass h (fun l => if l.length ∈ S then f l ⁻¹' B l.length else univ)
      (fun i => if i ∈ S then ρ (B i) else 1) (fun l => by
        have : IsProbabilityMeasure ν := by
          rw [← (h.2.2 0).map_eq]
          exact (Measure.isProbabilityMeasure_map_iff (h.2.2 0).aemeasurable).mpr inferInstance
        split_ifs with hl
        · rw [← (hf l).map_eq, Measure.map_apply_of_aemeasurable (hf l).aemeasurable (hB _ hl)]
        · exact measure_univ) n
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr
      fun i hi => Finset.mem_range.mpr (hn i hi)] at hm
    rw [← hm]
    congr 1
    ext ω
    simp only [mem_iInter, mem_preimage, mem_ofPred_eq, past_length]
    constructor
    · intro ha i _
      split_ifs with hi
      · exact ha i hi
      · trivial
    · intro ha i hi
      simpa [hi] using ha i (hn i hi)
  have one (i : ℕ) (B : Set F) (hB : MeasurableSet B) :
      P ((fun ω => f (past (W ω) i) (W ω i)) ⁻¹' B) = ρ B := by
    simpa using cyl {i} (fun _ => B) (fun _ _ => hB)
  refine ⟨Measurable.of_eval mz, ?_, fun i => ⟨(mz i).aemeasurable, ?_⟩⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S B hB
    rw [cyl S B hB]
    exact Finset.prod_congr rfl fun i hi => (one i _ (hB i hi)).symm
  · ext B hB
    rw [Measure.map_apply (mz i) hB, one i B hB]

end TetrominoDeposition.Ring.Sign
