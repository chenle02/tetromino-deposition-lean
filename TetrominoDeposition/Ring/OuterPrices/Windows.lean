/-
Le Chen. The two outer windows of a block are jointly independent of the middle window. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.OuterPrices.Target
public import TetrominoDeposition.Ring.ConditionalArray.WordIndep
public import TetrominoDeposition.Ring.ConditionalReturn.Interval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ring.OuterPrices

open Graphical Lift Returns

attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! The block readers of `Passages.slice_indep`, which are private there. -/

private def assemble {L n : ℕ} (y : Fin n → Sources L) : List (Letter L) :=
  List.ofFn fun i => ((y i).1,Cell.cell (y i).2)

private def readBlock {L : ℕ} (j m : ℕ) (z : ℕ → Sources L) :=
  assemble (fun i : Fin m => z (j+i.val))

private lemma readBlock_meas (L j m : ℕ) [NeZero L] : Measurable (readBlock (L:=L) j m) := by
  have h : Measurable (fun z : ℕ → Sources L => fun i : Fin m => z (j+i.val)) :=
    Measurable.of_eval fun i => measurable_pi_apply (j+i.val)
  exact (measurable_of_countable (assemble (L:=L) (n:=m))).comp h

private lemma block_law {L : ℕ} [NeZero L] {ν : Measure (Sources L)} {Z : Ω → ℕ → Sources L}
    (hz : IID P ν Z) (j m : ℕ) :
    IdentDistrib (readBlock j m ∘ Z) (readBlock 0 m ∘ Z) P P :=
  (((hz.later j).prefix_law m).identDistrib ((hz.later 0).prefix_law m)).comp
    (measurable_of_countable (assemble (L:=L) (n:=m)))

private lemma fixed_blocks {L : ℕ} [NeZero L] {ν : Measure (Sources L)} {Z : Ω → ℕ → Sources L}
    (hz : IID P ν Z) (j m n : ℕ) :
    IndepFun (readBlock j m ∘ Z) (readBlock (j+m) n ∘ Z) P := by
  have h := ((hz.later j).strip m).comp (measurable_of_countable (assemble (L:=L) (n:=m)))
    (readBlock_meas L 0 n)
  simpa only [comp_def,readBlock,Ring.later,Nat.zero_add,Nat.add_assoc] using h

private lemma block_slice (L : ℕ) [NeZero L] (n : Counts) (b : Cell.Bits) (s t : Time) :
    readBlock (total (sites L n) s) (total (sites L n) t - total (sites L n) s)
      (colourRanks L n b) = sliceWord L n b s t := by
  apply List.ext_getElem <;> simp [sliceWord,word,readBlock,assemble,letter]

private lemma block_append {L : ℕ} (j b c : ℕ) (z : ℕ → Sources L) :
    readBlock j (b+c) z = readBlock j b z ++ readBlock (j+b) c z := by
  simp [readBlock, assemble, List.ofFn_add, Nat.add_assoc]

/-- Split a block of length b + c after its first b letters. -/
private def blockPair {L : ℕ} (j b c : ℕ) (z : ℕ → Sources L) :=
  ((readBlock j (b+c) z).take b, (readBlock j (b+c) z).drop b)

private lemma blockPair_eq {L : ℕ} (j b c : ℕ) (z : ℕ → Sources L) :
    blockPair j b c z = (readBlock j b z, readBlock (j+b) c z) := by
  have hl : (readBlock j b z).length = b := by simp [readBlock, assemble]
  simp only [blockPair, block_append]
  rw [List.take_left' hl, List.drop_left' hl]

private lemma split_meas (L b : ℕ) :
    Measurable (fun l : List (Letter L) => (l.take b, l.drop b)) :=
  measurable_from_top

private lemma blockPair_meas (L j b c : ℕ) [NeZero L] :
    Measurable (blockPair (L:=L) j b c) :=
  (split_meas L b).comp (readBlock_meas L j (b+c))

private lemma pair_law {L : ℕ} [NeZero L] {ν : Measure (Sources L)} {Z : Ω → ℕ → Sources L}
    (hz : IID P ν Z) (j b c : ℕ) :
    IdentDistrib (blockPair j b c ∘ Z) (blockPair 0 b c ∘ Z) P P :=
  (block_law hz j (b+c)).comp (split_meas L b)

/-- The left window is independent of the middle and right windows taken together. -/
lemma left_indep [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits}
    {α : unitInterval} {s₀ s₁ s₂ s₃ : Time} (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M)
    (h01 : s₀ ≤ s₁) (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) :
    IndepFun (fun ω => sliceWord L (N ω) (M ω) s₀ s₁)
      (fun ω => (sliceWord L (N ω) (M ω) s₁ s₂, sliceWord L (N ω) (M ω) s₂ s₃)) P := by
  let K := total ∘ (sites L ∘ N)
  let Z := fun ω => colourRanks L (N ω) (M ω)
  obtain ⟨mk,hz,hi⟩ := colourRanks_law L hm
  let index (k : Time → ℕ) := (k s₀, k s₁ - k s₀, k s₂ - k s₁, k s₃ - k s₂)
  have ev (a : Time) : Measurable (fun k : Time → ℕ => k a) := measurable_pi_apply a
  have mi : Measurable index := (ev s₀).prodMk (((ev s₁).sub (ev s₀)).prodMk
    (((ev s₂).sub (ev s₁)).prodMk ((ev s₃).sub (ev s₂))))
  let m (d : ℕ × ℕ × ℕ × ℕ) := Nat.pair d.2.1 0
  let n (d : ℕ × ℕ × ℕ × ℕ) := Nat.pair d.2.2.1 d.2.2.2
  let f (d : ℕ × ℕ × ℕ × ℕ) := blockPair (L:=L) d.1 d.2.1 0
  let g (d : ℕ × ℕ × ℕ × ℕ) := blockPair (L:=L) (d.1+d.2.1) d.2.2.1 d.2.2.2
  let base (k : ℕ) := blockPair (L:=L) 0 k.unpair.1 k.unpair.2 ∘ Z
  -- The three increments of the total clock are independent.
  let t : Fin 4 → Time := ![s₀, s₁, s₂, s₃]
  have ht : Monotone t := by
    refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    fin_cases i
    · exact h01
    · exact h12
    · exact h23
  have h3 := total_steps L hm.1 3 t ht
  have mK (a : Time) : Measurable (fun ω => K ω a) := (ev a).comp mk
  have minc : ∀ i : Fin 3, Measurable (fun ω => K ω (t i.succ) - K ω (t i.castSucc)) :=
    fun i => (mK _).sub (mK _)
  have hinc := (h3.indepFun_prodMk minc 1 2 0 (by decide) (by decide)).symm
  have ih : IndepFun (m ∘ (index ∘ K)) (n ∘ (index ∘ K)) P :=
    hinc.comp (measurable_of_countable (fun a : ℕ => Nat.pair a 0))
      (measurable_of_countable (fun p : ℕ × ℕ => Nat.pair p.1 p.2))
  have lf (d : ℕ × ℕ × ℕ × ℕ) : IdentDistrib (f d ∘ Z) (base (m d)) P P := by
    simpa only [base, m, Nat.unpair_pair] using pair_law hz d.1 d.2.1 0
  have lg (d : ℕ × ℕ × ℕ × ℕ) : IdentDistrib (g d ∘ Z) (base (n d)) P P := by
    simpa only [base, n, Nat.unpair_pair] using pair_law hz (d.1+d.2.1) d.2.2.1 d.2.2.2
  have ind (d : ℕ × ℕ × ℕ × ℕ) : IndepFun (f d ∘ Z) (g d ∘ Z) P :=
    (fixed_blocks hz d.1 (d.2.1+0) (d.2.2.1+d.2.2.2)).comp (split_meas L d.2.1)
      (split_meas L d.2.2.1)
  have h := Passages.word_mixture (mi.comp mk) hz.1 (hi.comp mi measurable_id) m n ih f g
    (fun d => blockPair_meas L _ _ _) (fun d => blockPair_meas L _ _ _) ind base lf lg
  have h' := h.comp measurable_fst measurable_id
  refine h'.congr (Eventually.of_forall fun ω => ?_) ?_
  · change (blockPair (K ω s₀) (K ω s₁ - K ω s₀) 0 (Z ω)).1 = _
    rw [blockPair_eq]
    exact block_slice L (N ω) (M ω) s₀ s₁
  · filter_upwards [regular_ae hm.1] with ω hn
    change blockPair (K ω s₀ + (K ω s₁ - K ω s₀)) (K ω s₂ - K ω s₁) (K ω s₃ - K ω s₂) (Z ω) = _
    have m01 : K ω s₀ ≤ K ω s₁ := total_mono L hn h01
    have m12 : K ω s₁ ≤ K ω s₂ := total_mono L hn h12
    rw [blockPair_eq, Nat.add_sub_of_le m01, Nat.add_sub_of_le m12]
    exact Prod.ext (block_slice L (N ω) (M ω) s₁ s₂) (block_slice L (N ω) (M ω) s₂ s₃)

/-- If A is independent of (B,C) and B of C, then (A,C) is independent of B. -/
lemma outer_of_chain {W : Type*} [MeasurableSpace W] [Countable W] [MeasurableSingletonClass W]
    [IsProbabilityMeasure P] {A B C : Ω → W}
    (ma : Measurable A) (mb : Measurable B) (mc : Measurable C)
    (h1 : IndepFun A (fun ω => (B ω, C ω)) P) (h2 : IndepFun B C P) :
    IndepFun (fun ω => (A ω, C ω)) B P := by
  let F : Fin 3 → Ω → W := ![A, B, C]
  have mF : ∀ i, Measurable (F i) := by
    intro i; fin_cases i
    · exact ma
    · exact mb
    · exact mc
  have hF : iIndepFun F P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (mF i).aemeasurable]
    refine Measure.ext_of_singleton fun x => ?_
    rw [← Set.univ_pi_singleton, Measure.pi_pi, Fin.prod_univ_three,
      Measure.map_apply (Measurable.of_eval mF) (MeasurableSet.univ_pi
        fun _ => measurableSet_singleton _)]
    simp only [Measure.map_apply (mF _) (measurableSet_singleton _)]
    have e : (fun ω i => F i ω) ⁻¹' Set.univ.pi (fun i => {x i}) =
        A ⁻¹' {x 0} ∩ (fun ω => (B ω, C ω)) ⁻¹' {(x 1, x 2)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_singleton_iff, Set.mem_inter_iff,
        Prod.mk.injEq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      rfl
    have e2 : (fun ω => (B ω, C ω)) ⁻¹' {(x 1, x 2)} = B ⁻¹' {x 1} ∩ C ⁻¹' {x 2} := by
      ext ω; simp [Prod.mk.injEq]
    rw [e, h1.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
      (measurableSet_singleton _), e2, h2.measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton _) (measurableSet_singleton _), mul_assoc]
    rfl
  exact hF.indepFun_prodMk mF 0 2 1 (by decide) (by decide)

/-- The pair of outer windows is independent of the middle window. -/
lemma outer_indep [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Cell.Bits}
    {α : unitInterval} {s₀ s₁ s₂ s₃ : Time} (L : ℕ) [NeZero L] (hm : MarkedClocks α P N M)
    (h01 : s₀ ≤ s₁) (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) :
    IndepFun (fun ω => (sliceWord L (N ω) (M ω) s₀ s₁, sliceWord L (N ω) (M ω) s₂ s₃))
      (fun ω => sliceWord L (N ω) (M ω) s₁ s₂) P :=
  outer_of_chain (slice_meas L hm s₀ s₁) (slice_meas L hm s₁ s₂) (slice_meas L hm s₂ s₃)
    (left_indep L hm h01 h12 h23) (Passages.slice_indep L hm h12 h23)

end TetrominoDeposition.Ring.OuterPrices
